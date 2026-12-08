/******************************************************************************
 * Copyright 2022 TypeFox GmbH
 * This program and the accompanying materials are made available under the
 * terms of the MIT License, which is available in the project root.
 ******************************************************************************/

import { ATNState, DecisionState } from "./atn.js"
import { hashCombine, MergeCache, mergeContexts, PredictionContext } from "./prediction-context.js"

export interface DFA {
  start?: DFAState
  states: Record<string, DFAState>
  decision: number
  atnStartState: DecisionState
  // The rule stack of the parser which this DFA predicts for.
  // If it is not set, the DFA predicts for any rule stack by considering all call sites of a rule.
  context?: PredictionContext
  // The DFAs which take over once this DFA runs into a conflict, by the rule stack they predict for
  contextDFAs?: Map<string, DFA>
}

export interface DFAState {
  configs: ATNConfigSet
  edges: Record<number, DFAState>
  isAcceptState: boolean
  prediction: number
  // The prediction resolves a conflict which was found without taking the rule stack of the parser into account.
  // Such a conflict might not exist for the actual rule stack, so it has to be predicted again with it.
  requiresFullContext: boolean
  // The prediction resolves an ambiguity which has not been reported yet
  reportAmbiguity?: boolean
}

export const DFA_ERROR = {} as DFAState

export interface ATNConfig {
  state: ATNState
  alt: number
  // The rule calls which were entered since the start of the prediction, on top of the context it started with
  context: PredictionContext
  // Greater than 0 if the config left the rule of the decision without a context to return into
  reachesIntoOuterContext: number
}

export function getATNConfigHash(config: ATNConfig): number {
  return hashCombine(hashCombine(hashCombine(7, config.state.stateNumber), config.alt), config.context.hash)
}

export function equalATNConfigs(a: ATNConfig, b: ATNConfig): boolean {
  return a.alt === b.alt && a.state.stateNumber === b.state.stateNumber && a.context.equals(b.context)
}

// Upper bound for the alternatives of a decision, combines a state and an alternative into a single lookup key
const MAX_ALTERNATIVES = 0x10000

/**
 * A set of configs which holds at most one config per state and alternative.
 * The contexts of configs which share both are merged into one.
 */
export class ATNConfigSet {
  private lookup: Map<number, ATNConfig> | undefined = new Map()
  private configs: ATNConfig[] = []

  // Whether the configs were computed with the context of the parser.
  // If they were not, the bottom of a context stands for any context.
  readonly fullCtx: boolean

  constructor(fullCtx: boolean) {
    this.fullCtx = fullCtx
  }

  get size(): number {
    return this.configs.length
  }

  finalize(): void {
    // Drops the lookup to free up memory
    this.lookup = undefined
  }

  add(config: ATNConfig, mergeCache: MergeCache): void {
    const key = config.state.stateNumber * MAX_ALTERNATIVES + config.alt
    const existing = this.lookup!.get(key)
    if (existing === undefined) {
      this.lookup!.set(key, config)
      this.configs.push(config)
    } else {
      existing.context = mergeContexts(existing.context, config.context, !this.fullCtx, mergeCache)
      existing.reachesIntoOuterContext = Math.max(existing.reachesIntoOuterContext, config.reachesIntoOuterContext)
    }
  }

  get elements(): readonly ATNConfig[] {
    return this.configs
  }

  get alts(): number[] {
    // Multiple configs can belong to the same alternative
    return Array.from(new Set(this.configs.map((e) => e.alt))).sort((a, b) => a - b)
  }

  // A hash over all configs.
  // Collisions are resolved in `addDFAState` using `equals`
  get key(): string {
    let hash = 1
    for (const config of this.configs) {
      hash = hashCombine(hash, getATNConfigHash(config))
    }
    return (hash >>> 0).toString(36)
  }

  equals(other: ATNConfigSet): boolean {
    if (this.configs.length !== other.configs.length) {
      return false
    }
    for (let i = 0; i < this.configs.length; i++) {
      if (!equalATNConfigs(this.configs[i], other.configs[i])) {
        return false
      }
    }
    return true
  }
}
