/******************************************************************************
 * Copyright 2026 TypeFox GmbH
 * This program and the accompanying materials are made available under the
 * terms of the MIT License, which is available in the project root.
 ******************************************************************************/

import { ATNState } from "./atn.js"

// Marks the bottom of the stack ("$") among the return states of a context.
// Its state number sorts it behind every state of an ATN.
export const EMPTY_RETURN_STATE = { stateNumber: 0x7fffffff } as ATNState

/**
 * A graph-structured stack of rule calls, as used by the adaptive prediction.
 *
 * Each entry is a return state (the state to continue at once the called rule ends)
 * together with the parent context it returns into. A context with several entries
 * represents several stacks at once, which share their common parents.
 * The entries are sorted by the number of their return state, the bottom of the stack ("$") comes last.
 */
export class PredictionContext {
    readonly parents: (PredictionContext | undefined)[]
    readonly returnStates: ATNState[]
    readonly hash: number

    constructor(parents: (PredictionContext | undefined)[], returnStates: ATNState[]) {
        this.parents = parents
        this.returnStates = returnStates
        let hash = 1
        for (let i = 0; i < returnStates.length; i++) {
            hash = hashCombine(hash, parents[i]?.hash ?? 0)
            hash = hashCombine(hash, returnStates[i].stateNumber)
        }
        this.hash = hash
    }

    // Whether this is the bottom of the stack and nothing else
    isEmpty(): boolean {
        return this.returnStates[0] === EMPTY_RETURN_STATE
    }

    // Whether one of the represented stacks is exhausted
    hasEmptyPath(): boolean {
        return this.returnStates[this.returnStates.length - 1] === EMPTY_RETURN_STATE
    }

    equals(other: PredictionContext): boolean {
        if (this === other) {
            return true
        }
        const length = this.returnStates.length
        if (this.hash !== other.hash || length !== other.returnStates.length) {
            return false
        }
        for (let i = 0; i < length; i++) {
            if (this.returnStates[i].stateNumber !== other.returnStates[i].stateNumber) {
                return false
            }
            const parent = this.parents[i]
            const otherParent = other.parents[i]
            if (parent === undefined || otherParent === undefined) {
                if (parent !== otherParent) {
                    return false
                }
            } else if (!parent.equals(otherParent)) {
                return false
            }
        }
        return true
    }
}

export const EMPTY_CONTEXT = new PredictionContext([undefined], [EMPTY_RETURN_STATE])

export function pushContext(parent: PredictionContext, returnState: ATNState): PredictionContext {
    return new PredictionContext([parent], [returnState])
}

// Memoizes the merges of a single prediction
export type MergeCache = Map<PredictionContext, Map<PredictionContext, PredictionContext>>

/**
 * Merges two contexts into one which represents the stacks of both.
 *
 * If `rootIsWildcard` is set, the bottom of the stack stands for any context,
 * so it absorbs whatever it is merged with. This is the case as long as the prediction ignores
 * the context of the parser. Otherwise, the bottom of the stack is the end of the entry rule.
 */
export function mergeContexts(
    a: PredictionContext,
    b: PredictionContext,
    rootIsWildcard: boolean,
    cache: MergeCache
): PredictionContext {
    if (a.equals(b)) {
        return a
    }
    if (rootIsWildcard) {
        if (a.isEmpty()) {
            return a
        }
        if (b.isEmpty()) {
            return b
        }
    }
    const cached = cache.get(a)?.get(b) ?? cache.get(b)?.get(a)
    if (cached !== undefined) {
        return cached
    }

    const parents: (PredictionContext | undefined)[] = []
    const returnStates: ATNState[] = []
    const aLength = a.returnStates.length
    const bLength = b.returnStates.length
    let i = 0
    let j = 0
    while (i < aLength && j < bLength) {
        const aState = a.returnStates[i]
        const bState = b.returnStates[j]
        if (aState.stateNumber === bState.stateNumber) {
            const aParent = a.parents[i]
            // Only the bottom of the stack has no parent
            parents.push(aParent === undefined ? undefined : mergeContexts(aParent, b.parents[j]!, rootIsWildcard, cache))
            returnStates.push(aState)
            i++
            j++
        } else if (aState.stateNumber < bState.stateNumber) {
            parents.push(a.parents[i])
            returnStates.push(aState)
            i++
        } else {
            parents.push(b.parents[j])
            returnStates.push(bState)
            j++
        }
    }
    for (; i < aLength; i++) {
        parents.push(a.parents[i])
        returnStates.push(a.returnStates[i])
    }
    for (; j < bLength; j++) {
        parents.push(b.parents[j])
        returnStates.push(b.returnStates[j])
    }

    let merged = new PredictionContext(parents, returnStates)
    if (merged.equals(a)) {
        merged = a
    } else if (merged.equals(b)) {
        merged = b
    }
    let cachedForA = cache.get(a)
    if (cachedForA === undefined) {
        cachedForA = new Map()
        cache.set(a, cachedForA)
    }
    cachedForA.set(b, merged)
    return merged
}

export function hashCombine(hash: number, value: number): number {
    return (hash ^ (value + 0x9e3779b9 + (hash << 6) + (hash >>> 2))) | 0
}
