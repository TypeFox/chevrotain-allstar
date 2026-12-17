/******************************************************************************
 * Copyright 2022 TypeFox GmbH
 * This program and the accompanying materials are made available under the
 * terms of the MIT License, which is available in the project root.
 ******************************************************************************/

import {
    IToken,
    TokenType,
    tokenMatcher,
    tokenLabel,
    Rule,
    IProductionWithOccurrence,
    NonTerminal,
    Alternation,
    Option,
    RepetitionMandatory,
    RepetitionMandatoryWithSeparator,
    RepetitionWithSeparator,
    Repetition,
    Terminal,
    BaseParser,
    LLkLookaheadStrategy,
    ILookaheadValidationError,
    IOrAlt,
    getLookaheadPaths,
    OptionalProductionType,
    EOF
} from "chevrotain";
import {
    ATN,
    ATNState,
    ATN_RULE_STOP,
    AtomTransition,
    buildATNKey,
    buildCallSiteKey,
    createATN,
    DecisionState,
    EpsilonTransition,
    RuleTransition,
    Transition
} from "./atn.js";
import {
    ATNConfig,
    ATNConfigSet,
    DFA,
    DFAState,
    DFA_ERROR,
    equalATNConfigs,
    getATNConfigHash
} from "./dfa.js";
import {
    EMPTY_CONTEXT,
    EMPTY_RETURN_STATE,
    hashCombine,
    MergeCache,
    PredictionContext,
    pushContext
} from "./prediction-context.js";
import min from "lodash-es/min.js";
import flatMap from "lodash-es/flatMap.js";
import uniqBy from "lodash-es/uniqBy.js";
import map from "lodash-es/map.js";
import flatten from "lodash-es/flatten.js";
import forEach from "lodash-es/forEach.js";
import isEmpty from "lodash-es/isEmpty.js";
import reduce from "lodash-es/reduce.js";

type DFACache = (predicateSet: PredicateSet) => DFA

export type AmbiguityReport = (message: string) => void;

function createDFACache(startState: DecisionState, decision: number): DFACache {
    const map: Record<string, DFA | undefined> = {}
    return (predicateSet) => {
        const key = predicateSet.toString()
        let existing = map[key]
        if (existing !== undefined) {
            return existing
        } else {
            existing = {
                atnStartState: startState,
                decision,
                states: {}
            }
            map[key] = existing
            return existing
        }
    }
}

class PredicateSet {
    private predicates: boolean[] = []

    is(index: number): boolean {
        return index >= this.predicates.length || this.predicates[index]
    }

    set(index: number, value: boolean) {
        this.predicates[index] = value
    }

    toString(): string {
        let value = ""
        const size = this.predicates.length
        for (let i = 0; i < size; i++) {
            value += this.predicates[i] === true ? "1" : "0"
        }
        return value
    }
}

interface AdaptivePredictError {
    tokenPath: IToken[]
    possibleTokenTypes: TokenType[]
    actualToken: IToken
    // An alternative which reached the end of the rule of the decision before the input stopped matching
    finishedAlt: number | undefined
}

const EMPTY_PREDICATES = new PredicateSet()

export interface LLStarLookaheadOptions {
    logging?: AmbiguityReport
    // The incomplete flag is used when the input is very likely to be incomplete (e.g. during code completion)
    // In this case, the lookahead strategy will try to make educated guesses on which alternatives are more likely to be correct, even if they don't fully match the input
    incomplete?: boolean
}

export class LLStarLookaheadStrategy extends LLkLookaheadStrategy {

    private atn: ATN;
    private dfas: DFACache[];
    private logging: AmbiguityReport;
    private incomplete: boolean;

    constructor(options?: LLStarLookaheadOptions) {
        super();
        this.logging = options?.logging ?? ((message) => console.log(message));
        this.incomplete = options?.incomplete ?? false;
    }

    override initialize(options: { rules: Rule[] }): void {
        this.atn = createATN(options.rules);
        this.dfas = initATNSimulator(this.atn);
    }

    override validateAmbiguousAlternationAlternatives(): ILookaheadValidationError[] {
        return [];
    }

    override validateEmptyOrAlternatives(): ILookaheadValidationError[] {
        return [];
    }

    override buildLookaheadForAlternation(options: {
        prodOccurrence: number;
        rule: Rule;
        maxLookahead: number;
        hasPredicates: boolean;
        dynamicTokensEnabled: boolean
    }): (this: BaseParser, orAlts?: IOrAlt<any>[] | undefined) => number | undefined {
        const { prodOccurrence, rule, hasPredicates, dynamicTokensEnabled } = options;
        const dfas = this.dfas;
        const logging = this.logging;
        const incomplete = this.incomplete;
        const key = buildATNKey(rule, 'Alternation', prodOccurrence);
        const decisionState = this.atn.decisionMap[key];
        const decisionIndex = decisionState.decision;
        const partialAlts: (TokenType | undefined)[][] = map(
            getLookaheadPaths({
                maxLookahead: 1,
                occurrence: prodOccurrence,
                prodType: "Alternation",
                rule: rule
            }),
            (currAlt) => map(currAlt, (path) => path[0])
        )

        if (isLL1Sequence(partialAlts, false) && !dynamicTokensEnabled) {
            const choiceToAlt = reduce(
                partialAlts,
                (result, currAlt, idx) => {
                    forEach(currAlt, (currTokType) => {
                        if (currTokType) {
                            result[currTokType.tokenTypeIdx!] = idx
                            forEach(currTokType.categoryMatches!, (currExtendingType) => {
                                result[currExtendingType] = idx
                            })
                        }
                    })
                    return result
                },
                {} as Record<number, number>
            )

            if (hasPredicates) {
                return function (this: BaseParser, orAlts) {
                    const nextToken = this.LA_FAST(1)
                    const prediction: number | undefined = choiceToAlt[nextToken.tokenTypeIdx]
                    if (orAlts !== undefined && prediction !== undefined) {
                        const gate = orAlts[prediction]?.GATE
                        if (gate !== undefined && gate.call(this) === false) {
                            return undefined;
                        }
                    }
                    return prediction
                }
            } else {
                return function (this: BaseParser): number | undefined {
                    const nextToken = this.LA_FAST(1)
                    return choiceToAlt[nextToken.tokenTypeIdx];
                }
            }
        } else if (hasPredicates) {
            return function (this: BaseParser, orAlts) {
                const predicates = new PredicateSet()
                const length = orAlts === undefined ? 0 : orAlts.length
                for (let i = 0; i < length; i++) {
                    const gate = orAlts?.[i].GATE
                    predicates.set(i, gate === undefined || gate.call(this))
                }
                const result = adaptivePredict.call(this, dfas, decisionIndex, predicates, logging, incomplete);
                return typeof result === 'number' ? result : result.finishedAlt;
            }
        } else {
            return function (this: BaseParser) {
                const result = adaptivePredict.call(this, dfas, decisionIndex, EMPTY_PREDICATES, logging, incomplete);
                // If no alternative matches the input, take one which at least matches the start of it,
                // so that the error is reported where it actually occurs
                return typeof result === 'number' ? result : result.finishedAlt;
            }
        }
    }

    override buildLookaheadForOptional(options: {
        prodOccurrence: number;
        prodType: OptionalProductionType;
        rule: Rule;
        maxLookahead: number;
        dynamicTokensEnabled: boolean
    }): (this: BaseParser) => boolean {
        const { prodOccurrence, rule, prodType, dynamicTokensEnabled } = options;
        const dfas = this.dfas;
        const logging = this.logging;
        const incomplete = this.incomplete;
        const key = buildATNKey(rule, prodType, prodOccurrence);
        const decisionState = this.atn.decisionMap[key];
        const decisionIndex = decisionState.decision;
        const buildAdaptivePredict = (onError: (this: BaseParser) => boolean) =>
            function (this: BaseParser): boolean {
                const result = adaptivePredict.call(this, dfas, decisionIndex, EMPTY_PREDICATES, logging, incomplete)
                // A prediction error means the input matches neither entering nor exiting the production
                return typeof result === "object" ? onError.call(this) : result === 0
            }
        const alts = map(
            getLookaheadPaths({
                maxLookahead: 1,
                occurrence: prodOccurrence,
                prodType,
                rule
            }),
            (e) => {
              return map(e, (g) => g[0])
            }
          )
        
          if (isLL1Sequence(alts) && alts[0][0] && !dynamicTokensEnabled) {
            const alt = alts[0]
            const singleTokensTypes = flatten(alt)
            let ll1Lookahead: (this: BaseParser) => boolean
        
            if (
              singleTokensTypes.length === 1 &&
              isEmpty(singleTokensTypes[0].categoryMatches)
            ) {
              const expectedTokenType = singleTokensTypes[0]
              const expectedTokenUniqueKey = expectedTokenType.tokenTypeIdx
        
              ll1Lookahead = function (this: BaseParser): boolean {
                return this.LA_FAST(1).tokenTypeIdx === expectedTokenUniqueKey
              }
            } else {
              const choiceToAlt = reduce(
                singleTokensTypes,
                (result, currTokType) => {
                  if (currTokType !== undefined) {
                    result[currTokType.tokenTypeIdx!] = true
                    forEach(currTokType.categoryMatches, (currExtendingType) => {
                      result[currExtendingType] = true
                    })
                  }
                  return result
                },
                {} as Record<number, boolean>
              )
        
              ll1Lookahead = function (this: BaseParser): boolean {
                const nextToken = this.LA_FAST(1)
                return choiceToAlt[nextToken.tokenTypeIdx] === true
              }
            }
            if (!optionalHasFollowConflict(decisionState)) {
              return ll1Lookahead
            }
            // On erroneous input, fall back to the local LL(1) decision,
            // so that the error is reported where it actually occurs
            return buildAdaptivePredict(ll1Lookahead)
          }
          return buildAdaptivePredict(function () { return false })
    }

}

function isLL1Sequence(sequences: (TokenType | undefined)[][], allowEmpty = true): boolean {
    const fullSet = new Set<number>()

    for (const alt of sequences) {
        const altSet = new Set<number>()
        for (const tokType of alt) {
            if (tokType === undefined) {
                if (allowEmpty) {
                    // Epsilon production encountered
                    break
                } else {
                    return false;
                }
            }
            const indices = [tokType.tokenTypeIdx!].concat(tokType.categoryMatches!)
            for (const index of indices) {
                if (fullSet.has(index)) {
                    if (!altSet.has(index)) {
                        return false
                    }
                } else {
                    fullSet.add(index)
                    altSet.add(index)
                }
            }
        }
    }
    return true
}

// Collects the set of token type indices reachable first from `start`, following
// epsilon and rule (descend into callee) edges. With `outerContext`, the traversal
// continues behind the end of a rule at the follow states of all of its call sites,
// yielding the cross-rule FOLLOW set. The shared visited set guards against
// infinite recursion through recursive or transitive follows.
function firstSet(start: ATNState, outerContext: boolean): Set<number> {
    const result = new Set<number>()
    const visited = new Set<ATNState>()
    const queue: ATNState[] = [start]
    while (queue.length > 0) {
        const current = queue.shift()!
        if (visited.has(current)) {
            continue
        }
        visited.add(current)
        if (current.type === ATN_RULE_STOP && !outerContext) {
            continue
        }
        for (const transition of current.transitions) {
            if (transition instanceof AtomTransition) {
                result.add(transition.tokenType.tokenTypeIdx!)
                for (const category of transition.tokenType.categoryMatches!) {
                    result.add(category)
                }
            } else {
                // Epsilon and rule transitions: descend into the target
                queue.push(transition.target)
            }
        }
    }
    return result
}

// Reports whether an optional/loop guard's local LL(1) decision would be wrong
// once the outer context is taken into account. This happens when the tokens
// that enter (or continue) the production overlap with the tokens that can
// follow it after exiting. A single lookahead token then cannot decide, so the
// decision must fall back to LL(*) adaptive prediction.
function optionalHasFollowConflict(decisionState: DecisionState): boolean {
    const enterTransition = decisionState.transitions[0]
    const exitTransition = decisionState.transitions[1]
    if (enterTransition === undefined || exitTransition === undefined) {
        return false
    }
    const enter = firstSet(enterTransition.target, false)
    const exit = firstSet(exitTransition.target, true)
    for (const id of enter) {
        if (exit.has(id)) {
            return true
        }
    }
    return false
}

function initATNSimulator(atn: ATN): DFACache[] {
    const decisionLength = atn.decisionStates.length
    const decisionToDFA: DFACache[] = Array(decisionLength)
    for (let i = 0; i < decisionLength; i++) {
        decisionToDFA[i] = createDFACache(atn.decisionStates[i], i)
    }
    return decisionToDFA;
}

/**
 * Predicts the alternative of a decision in two stages, following the ALL(*) algorithm of ANTLR.
 *
 * The first stage (SLL) ignores the rule stack of the parser: Wherever the prediction runs into the end
 * of a rule without knowing its caller, it continues at all call sites of that rule.
 *
 * Considering all call sites can result in conflicts which do not exist in the actual context.
 * Once the first stage runs into a conflict, the second stage (LL) starts over with the rule stack of the parser.
 *
 * The results of both stages are cached in a DFA. Unlike in ANTLR, this includes the second stage,
 * which uses a separate DFA for each rule stack.
 */
function adaptivePredict(
    this: BaseParser,
    dfaCaches: DFACache[],
    decision: number,
    predicateSet: PredicateSet,
    logging: AmbiguityReport,
    incomplete: boolean
): number | AdaptivePredictError {
    const dfa = dfaCaches[decision](predicateSet)
    return performLookahead.apply(this, [dfa, predicateSet, logging, incomplete])
}

function performLookahead(
    this: BaseParser,
    dfa: DFA,
    predicateSet: PredicateSet,
    logging: AmbiguityReport,
    incomplete: boolean,
): number | AdaptivePredictError {
    let previousD = dfa.start
    if (previousD === undefined) {
        const fullCtx = dfa.context !== undefined
        const closure = computeStartState(dfa.atnStartState, dfa.context ?? EMPTY_CONTEXT, fullCtx, predicateSet)
        previousD = addDFAState(dfa, newDFAState(closure))
        dfa.start = previousD
    }

    let i = 1
    const path: IToken[] = []
    // Using LA_FAST is fine here
    let t = this.LA_FAST(i++)

    while (true) {
        let d = getExistingTargetState(previousD, t)
        if (d === undefined) {
            d = computeLookaheadTarget(dfa, previousD, t)
        }

        if (d === DFA_ERROR) {
            if (incomplete === true && dfa.context === undefined && tokenMatcher(t, EOF)) {
                // Unlike at a regular token, this error doesn't imply an error of the second stage:
                // The alternatives might have competed until the end of the input only because all call sites were considered,
                // while the actual context already decides between them before that
                const contextDFA = getContextDFA(this, dfa)
                if (contextDFA !== undefined) {
                    const result = performLookahead.apply(this, [contextDFA, predicateSet, logging, incomplete])
                    if (typeof result === "number") {
                        return result
                    }
                }
            }
            return buildAdaptivePredictError(dfa, path, previousD.configs, t)
        }

        if (d.isAcceptState === true) {
            if (incomplete === true && tokenMatcher(t, EOF)) {
                // We run into this case, when we reached the end of the input, but we are in the middle of evaluating a lookahead sequence
                // The sequence is incomplete, but we can still make an educated guess on which alternative is more likely to be correct
                const bestGuess = getBestGuess(previousD.configs)
                if (bestGuess !== undefined) {
                    return bestGuess
                }
            }
            if (d.requiresFullContext === true) {
                const contextDFA = getContextDFA(this, dfa)
                if (contextDFA !== undefined) {
                    return performLookahead.apply(this, [contextDFA, predicateSet, logging, incomplete])
                }
            }
            if (d.reportAmbiguity === true) {
                d.reportAmbiguity = false
                reportLookaheadAmbiguity.apply(this, [dfa, i - 1, d.configs.alts, logging])
            }
            return d.prediction
        }

        previousD = d
        path.push(t)
        // We might be reading out of bounds
        // Therefore, no LA_FAST here
        t = this.LA(i++)
    }
}

function computeLookaheadTarget(
    dfa: DFA,
    previousD: DFAState,
    token: IToken
): DFAState {
    const fullCtx = dfa.context !== undefined
    const reach = computeReachSet(previousD.configs, token, fullCtx)
    if (reach === undefined) {
        addDFAEdge(dfa, previousD, token, DFA_ERROR)
        return DFA_ERROR
    }

    let newState = newDFAState(reach)
    const predictedAlt = getUniqueAlt(reach)

    if (predictedAlt !== undefined) {
        newState.isAcceptState = true
        newState.prediction = predictedAlt
    } else if (!fullCtx) {
        if (hasConflictTerminatingPrediction(reach)) {
            // The conflict might not exist in the actual context
            // The prediction is only used if that context is not available
            newState.isAcceptState = true
            newState.requiresFullContext = true
            newState.prediction = min(reach.alts)!
        }
    } else {
        // Multiple alternatives match the same input, even in the actual context
        // Nothing can be learned behind the end of the input, so the prediction is resolved there in any case
        const viableAlt = getSingleViableAlt(getConflictingAltSubsets(reach))
            ?? (tokenMatcher(token, EOF) ? min(reach.alts) : undefined)
        if (viableAlt !== undefined) {
            newState.isAcceptState = true
            newState.reportAmbiguity = true
            newState.prediction = viableAlt
        }
    }

    newState = addDFAEdge(dfa, previousD, token, newState)
    return newState
}

interface ParserInternals {
    RULE_STACK: number[]
    RULE_STACK_IDX: number
    RULE_OCCURRENCE_STACK: number[]
    shortRuleNameToFull: Record<number, string>
}

// The DFAs of a decision are dropped once this many rule stacks were seen, so that their number stays bounded
const MAX_CONTEXT_DFAS = 1000

// Returns the DFA which predicts the decision with the current rule stack of the parser.
// Chevrotain has no public API for that stack, so this returns `undefined` if it is not as expected.
function getContextDFA(parser: BaseParser, dfa: DFA): DFA | undefined {
    const internals = parser as unknown as ParserInternals
    const depth = internals.RULE_STACK_IDX
    let key = String(internals.RULE_STACK[0])
    for (let i = 1; i <= depth; i++) {
        key += "," + internals.RULE_STACK[i] + ":" + internals.RULE_OCCURRENCE_STACK[i]
    }
    const contextDFAs = (dfa.contextDFAs ??= new Map())
    let contextDFA = contextDFAs.get(key)
    if (contextDFA === undefined) {
        const atn = dfa.atnStartState.atn
        let context = EMPTY_CONTEXT
        for (let i = 1; i <= depth; i++) {
            const caller = internals.shortRuleNameToFull[internals.RULE_STACK[i - 1]]
            const callee = internals.shortRuleNameToFull[internals.RULE_STACK[i]]
            const followState = atn.callSites[buildCallSiteKey(caller, callee, internals.RULE_OCCURRENCE_STACK[i])]
            if (followState === undefined) {
                return undefined
            }
            context = pushContext(context, followState)
        }
        if (contextDFAs.size >= MAX_CONTEXT_DFAS) {
            contextDFAs.clear()
        }
        contextDFA = {
            atnStartState: dfa.atnStartState,
            decision: dfa.decision,
            states: {},
            context
        }
        contextDFAs.set(key, contextDFA)
    }
    return contextDFA
}

function reportLookaheadAmbiguity(
    this: BaseParser,
    dfa: DFA,
    lookahead: number,
    ambiguityIndices: number[],
    logging: AmbiguityReport
) {
    const prefixPath: TokenType[] = []
    for (let i = 1; i <= lookahead; i++) {
        prefixPath.push(this.LA(i).tokenType)
    }
    const atnState = dfa.atnStartState
    const topLevelRule = atnState.rule
    const production = atnState.production
    const message = buildAmbiguityError({
        topLevelRule,
        ambiguityIndices,
        production,
        prefixPath
    })
    logging(message)
}

function buildAmbiguityError(options: {
    topLevelRule: Rule
    prefixPath: TokenType[]
    ambiguityIndices: number[]
    production: IProductionWithOccurrence
}): string {
    const pathMsg = map(options.prefixPath, (currtok) =>
        tokenLabel(currtok)
    ).join(", ")
    const occurrence =
        options.production.idx === 0 ? "" : options.production.idx
    let currMessage =
        `Ambiguous Alternatives Detected: <${options.ambiguityIndices.join(
            ", "
        )}> in <${getProductionDslName(options.production)}${occurrence}>` +
        ` inside <${options.topLevelRule.name}> Rule,\n` +
        `<${pathMsg}> may appears as a prefix path in all these alternatives.\n`

    currMessage =
        currMessage +
        `See: https://chevrotain.io/docs/guide/resolving_grammar_errors.html#AMBIGUOUS_ALTERNATIVES\n` +
        `For Further details.`
    return currMessage
}

function getProductionDslName(prod: IProductionWithOccurrence): string {
    if (prod instanceof NonTerminal) {
        return "SUBRULE"
    } else if (prod instanceof Option) {
        return "OPTION"
    } else if (prod instanceof Alternation) {
        return "OR"
    } else if (prod instanceof RepetitionMandatory) {
        return "AT_LEAST_ONE"
    } else if (prod instanceof RepetitionMandatoryWithSeparator) {
        return "AT_LEAST_ONE_SEP"
    } else if (prod instanceof RepetitionWithSeparator) {
        return "MANY_SEP"
    } else if (prod instanceof Repetition) {
        return "MANY"
    } else if (prod instanceof Terminal) {
        return "CONSUME"
    } else {
        throw Error("non exhaustive match")
    }
}

function buildAdaptivePredictError(
    dfa: DFA,
    path: IToken[],
    previous: ATNConfigSet,
    current: IToken
): AdaptivePredictError {
    const nextTransitions = flatMap(
        previous.elements,
        (e) => e.state.transitions
    )
    const nextTokenTypes = uniqBy(
        nextTransitions
            .filter((e): e is AtomTransition => e instanceof AtomTransition)
            .map((e) => e.tokenType),
        (e) => e.tokenTypeIdx
    )
    return {
        actualToken: current,
        possibleTokenTypes: nextTokenTypes,
        tokenPath: path,
        finishedAlt: getLastFinishedAlt(dfa, path)
    }
}

// Returns the alternative which reached the end of the rule of the decision last, before the input stopped matching.
// Such an alternative usually doesn't survive until the mismatch: Its configs are dropped
// as soon as a token doesn't follow the rule, even though other alternatives still match that token.
// Therefore, this walks along all states of the lookahead path. Their edges already exist at this point.
function getLastFinishedAlt(dfa: DFA, path: IToken[]): number | undefined {
    let state = dfa.start
    let alt: number | undefined
    for (let i = 0; state !== undefined && state !== DFA_ERROR; i++) {
        alt = getAltThatFinishedDecisionRule(state.configs) ?? alt
        if (i >= path.length) {
            break
        }
        state = getExistingTargetState(state, path[i])
    }
    return alt
}

function getAltThatFinishedDecisionRule(configs: ATNConfigSet): number | undefined {
    let alt: number | undefined
    for (const c of configs.elements) {
        const finished = c.reachesIntoOuterContext > 0 || (c.state.type === ATN_RULE_STOP && c.context.hasEmptyPath())
        if (finished && (alt === undefined || c.alt < alt)) {
            alt = c.alt
        }
    }
    return alt
}

function getExistingTargetState(
    state: DFAState,
    token: IToken
): DFAState | undefined {
    return state.edges[token.tokenTypeIdx]
}

function computeReachSet(
    configs: ATNConfigSet,
    token: IToken,
    fullCtx: boolean
): ATNConfigSet | undefined {
    const mergeCache: MergeCache = new Map()
    const intermediate = new ATNConfigSet(fullCtx)
    const endOfInput = tokenMatcher(token, EOF)
    let skippedStopStates: ATNConfig[] | undefined

    for (const c of configs.elements) {
        if (c.state.type === ATN_RULE_STOP) {
            // The config has reached the end of the entry rule, so it cannot match a token
            // Without the rule stack, it only stands for the end of the input
            // With it, the config also remains for other tokens under the condition below
            if (fullCtx || endOfInput) {
                (skippedStopStates ??= []).push(c)
            }
            continue
        }
        const transitionLength = c.state.transitions.length
        for (let i = 0; i < transitionLength; i++) {
            const transition = c.state.transitions[i]
            const target = getReachableTarget(transition, token)
            if (target !== undefined) {
                intermediate.add({
                    state: target,
                    alt: c.alt,
                    context: c.context,
                    reachesIntoOuterContext: c.reachesIntoOuterContext
                }, mergeCache)
            }
        }
    }

    let reach: ATNConfigSet | undefined

    if (skippedStopStates === undefined && !endOfInput) {
        // The closure is not required if the alternative is already unique
        if (intermediate.size === 1 || getUniqueAlt(intermediate) !== undefined) {
            reach = intermediate
        }
    }

    if (reach === undefined) {
        reach = new ATNConfigSet(fullCtx)
        const closureBusy: ClosureBusy = new Map()
        for (const c of intermediate.elements) {
            closure(c, reach, closureBusy, mergeCache)
        }
    }

    if (endOfInput) {
        // Nothing follows the end of the input, only the configs which completed their rule remain
        reach = removeAllConfigsNotInRuleStopState(reach, mergeCache)
    }

    // With the full context, the configs which already reached the end of the entry rule only remain
    // if no other config reached it by matching the token, so that the longest match takes precedence
    if (skippedStopStates !== undefined && (!fullCtx || !hasConfigInRuleStopState(reach))) {
        for (const c of skippedStopStates) {
            reach.add(c, mergeCache)
        }
    }

    return reach.size === 0 ? undefined : reach
}

function removeAllConfigsNotInRuleStopState(configs: ATNConfigSet, mergeCache: MergeCache): ATNConfigSet {
    if (allConfigsInRuleStopStates(configs)) {
        return configs
    }
    const result = new ATNConfigSet(configs.fullCtx)
    for (const c of configs.elements) {
        if (c.state.type === ATN_RULE_STOP) {
            result.add(c, mergeCache)
        }
    }
    return result
}

function getReachableTarget(
    transition: Transition,
    token: IToken
): ATNState | undefined {
    if (
        transition instanceof AtomTransition &&
        tokenMatcher(token, transition.tokenType)
    ) {
        return transition.target
    }
    return undefined
}

function getUniqueAlt(configs: ATNConfigSet): number | undefined {
    let alt: number | undefined
    for (const c of configs.elements) {
        if (alt === undefined) {
            alt = c.alt
        } else if (alt !== c.alt) {
            return undefined
        }
    }
    return alt
}

function newDFAState(closure: ATNConfigSet): DFAState {
    return {
        configs: closure,
        edges: {},
        isAcceptState: false,
        requiresFullContext: false,
        prediction: -1
    }
}

function addDFAEdge(
    dfa: DFA,
    from: DFAState,
    token: IToken,
    to: DFAState
): DFAState {
    to = addDFAState(dfa, to)
    from.edges[token.tokenTypeIdx] = to
    return to
}

function addDFAState(dfa: DFA, state: DFAState): DFAState {
    if (state === DFA_ERROR) {
        return state
    }
    // Repetitions have the same config set
    // Therefore, storing the key of the config in a map allows us to create a loop in our DFA
    let mapKey = state.configs.key
    let existing = dfa.states[mapKey]
    // The key is a hash; on a collision with a different config set, probe the next key
    // The start state is never an accept state, even if its configs already decide the prediction.
    // At the end of the input, the reach set can be equal to the configs of the start state.
    // The accept state of that reach set has to remain a separate state:
    // Otherwise, the start state loops into itself and the prediction never terminates.
    while (existing !== undefined && (existing.isAcceptState !== state.isAcceptState || !existing.configs.equals(state.configs))) {
        mapKey += "!"
        existing = dfa.states[mapKey]
    }
    if (existing !== undefined) {
        return existing
    }
    state.configs.finalize()
    dfa.states[mapKey] = state
    return state
}

function computeStartState(
    atnState: DecisionState,
    context: PredictionContext,
    fullCtx: boolean,
    predicateSet: PredicateSet
): ATNConfigSet {
    const mergeCache: MergeCache = new Map()
    const configs = new ATNConfigSet(fullCtx)

    const numberOfTransitions = atnState.transitions.length
    for (let i = 0; i < numberOfTransitions; i++) {
        if (predicateSet.is(i) === false) {
            continue
        }
        const config: ATNConfig = {
            state: atnState.transitions[i].target,
            alt: i,
            context,
            reachesIntoOuterContext: 0
        }
        closure(config, configs, new Map(), mergeCache)
    }

    return configs
}

// The configs which already left a rule through its stop state during a closure
// Guards against infinite recursion through (transitively) recursive rules
type ClosureBusy = Map<number, ATNConfig[]>

// Returns false if the config is already part of the set
function addToClosureBusy(closureBusy: ClosureBusy, config: ATNConfig): boolean {
    const hash = getATNConfigHash(config)
    const bucket = closureBusy.get(hash)
    if (bucket === undefined) {
        closureBusy.set(hash, [config])
        return true
    }
    for (const existing of bucket) {
        if (equalATNConfigs(existing, config)) {
            return false
        }
    }
    bucket.push(config)
    return true
}

function closure(
    config: ATNConfig,
    configs: ATNConfigSet,
    closureBusy: ClosureBusy,
    mergeCache: MergeCache
): void {
    if (config.state.type === ATN_RULE_STOP) {
        const context = config.context
        if (!context.isEmpty()) {
            // Return to the callers of the rule
            const length = context.returnStates.length
            for (let i = 0; i < length; i++) {
                const returnState = context.returnStates[i]
                if (returnState !== EMPTY_RETURN_STATE) {
                    closure({
                        state: returnState,
                        alt: config.alt,
                        context: context.parents[i]!,
                        reachesIntoOuterContext: config.reachesIntoOuterContext
                    }, configs, closureBusy, mergeCache)
                } else if (configs.fullCtx) {
                    configs.add({ ...config, context: EMPTY_CONTEXT }, mergeCache)
                } else {
                    closureWork(config, configs, closureBusy, mergeCache)
                }
            }
            return
        } else if (configs.fullCtx) {
            // Reached the end of the entry rule
            configs.add(config, mergeCache)
            return
        }
        // The caller of the rule is unknown, `closureWork` continues at all of its call sites
    }
    closureWork(config, configs, closureBusy, mergeCache)
}

function closureWork(
    config: ATNConfig,
    configs: ATNConfigSet,
    closureBusy: ClosureBusy,
    mergeCache: MergeCache
): void {
    const p = config.state
    const leavesRule = p.type === ATN_RULE_STOP

    // A rule might be the entry rule, no matter how many call sites it has
    // Its stop state has to remain as well, so that the alternative is still viable at the end of the input
    if (!p.epsilonOnlyTransitions || leavesRule) {
        configs.add(config, mergeCache)
    }

    const transitionLength = p.transitions.length
    for (let i = 0; i < transitionLength; i++) {
        const transition = p.transitions[i]
        const c = getEpsilonTarget(config, transition)

        if (c !== undefined) {
            if (leavesRule) {
                c.reachesIntoOuterContext++
                if (!addToClosureBusy(closureBusy, c)) {
                    continue
                }
            }
            closure(c, configs, closureBusy, mergeCache)
        }
    }
}

function getEpsilonTarget(
    config: ATNConfig,
    transition: Transition
): ATNConfig | undefined {
    if (transition instanceof EpsilonTransition) {
        return {
            state: transition.target,
            alt: config.alt,
            context: config.context,
            reachesIntoOuterContext: config.reachesIntoOuterContext
        }
    } else if (transition instanceof RuleTransition) {
        return {
            state: transition.target,
            alt: config.alt,
            context: pushContext(config.context, transition.followState),
            reachesIntoOuterContext: config.reachesIntoOuterContext
        }
    }
    return undefined
}

function hasConfigInRuleStopState(configs: ATNConfigSet): boolean {
    for (const c of configs.elements) {
        if (c.state.type === ATN_RULE_STOP) {
            return true
        }
    }
    return false
}

function allConfigsInRuleStopStates(configs: ATNConfigSet): boolean {
    for (const c of configs.elements) {
        if (c.state.type !== ATN_RULE_STOP) {
            return false
        }
    }
    return true
}

// Whether the prediction without the full context cannot make any progress on the configs:
// Multiple alternatives are at the same state with the same context,
// and no state is left which could tell the alternatives apart later on.
function hasConflictTerminatingPrediction(configs: ATNConfigSet): boolean {
    if (allConfigsInRuleStopStates(configs)) {
        return true
    }
    return hasConflictingAltSubset(getConflictingAltSubsets(configs)) && !hasStateAssociatedWithOneAlt(configs)
}

// Groups the alternatives of the configs by their state and context
function getConflictingAltSubsets(configs: ATNConfigSet): Set<number>[] {
    const buckets = new Map<number, { config: ATNConfig, alts: Set<number> }[]>()
    const subsets: Set<number>[] = []
    for (const c of configs.elements) {
        const hash = hashCombine(c.state.stateNumber, c.context.hash)
        let bucket = buckets.get(hash)
        if (bucket === undefined) {
            bucket = []
            buckets.set(hash, bucket)
        }
        let entry = bucket.find(e => e.config.state.stateNumber === c.state.stateNumber && e.config.context.equals(c.context))
        if (entry === undefined) {
            entry = { config: c, alts: new Set() }
            bucket.push(entry)
            subsets.push(entry.alts)
        }
        entry.alts.add(c.alt)
    }
    return subsets
}

function hasConflictingAltSubset(altSubsets: Set<number>[]): boolean {
    for (const alts of altSubsets) {
        if (alts.size > 1) {
            return true
        }
    }
    return false
}

function hasStateAssociatedWithOneAlt(configs: ATNConfigSet): boolean {
    const stateToAlts = new Map<number, Set<number>>()
    for (const c of configs.elements) {
        let alts = stateToAlts.get(c.state.stateNumber)
        if (alts === undefined) {
            alts = new Set()
            stateToAlts.set(c.state.stateNumber, alts)
        }
        alts.add(c.alt)
    }
    for (const alts of Array.from(stateToAlts.values())) {
        if (alts.size === 1) {
            return true
        }
    }
    return false
}

// Returns the alternative which every subset resolves to by choosing its first alternative, if there is one
function getSingleViableAlt(altSubsets: Set<number>[]): number | undefined {
    let result: number | undefined
    for (const alts of altSubsets) {
        const minAlt = min(Array.from(alts))!
        if (result === undefined) {
            result = minAlt
        } else if (result !== minAlt) {
            return undefined
        }
    }
    return result
}

function getBestGuess(configs: ATNConfigSet): number | undefined {
    let bestAlt: number | undefined = undefined
    for (const c of configs.elements) {
        // Ignore stop states
        if (c.state.type === ATN_RULE_STOP) {
            continue
        }
        if (bestAlt === undefined) {
            bestAlt = c.alt
        } else if (bestAlt !== c.alt) {
            return undefined;
        }
    }
    return bestAlt;
}
