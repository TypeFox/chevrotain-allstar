/******************************************************************************
 * Copyright 2026 TypeFox GmbH
 * This program and the accompanying materials are made available under the
 * terms of the MIT License, which is available in the project root.
 ******************************************************************************/

import { describe, expect, it } from "vitest"
import { ATNConfigSet } from "./dfa.js"
import { ATNState } from "./atn.js"
import { EMPTY_CONTEXT, mergeContexts, PredictionContext, pushContext } from "./prediction-context.js"

function state(stateNumber: number): ATNState {
  return { stateNumber } as ATNState
}

function context(...returnStates: number[]): PredictionContext {
  return returnStates.reduce((parent, returnState) => pushContext(parent, state(returnState)), EMPTY_CONTEXT)
}

function configSet(stackDepth: number, configs: number): ATNConfigSet {
  const set = new ATNConfigSet(false)
  for (let i = 0; i < configs; i++) {
    const stack: number[] = []
    for (let j = 0; j < stackDepth; j++) {
      stack.push(i * stackDepth + j)
    }
    set.add({ state: state(i), alt: i % 3, context: context(...stack), reachesIntoOuterContext: 0 }, new Map())
  }
  return set
}

describe("ATNConfigSet", () => {
  it("has a short key independent of the config set size (#8)", () => {
    const small = configSet(1, 1)
    const large = configSet(50, 1000)
    expect(large.key.length).toBeLessThan(16)
    expect(large.key).toBe(configSet(50, 1000).key)
    expect(large.key).not.toBe(small.key)
    expect(configSet(50, 999).key).not.toBe(large.key)
  })

  it("compares config sets by content", () => {
    expect(configSet(5, 10).equals(configSet(5, 10))).toBe(true)
    expect(configSet(5, 10).equals(configSet(5, 9))).toBe(false)
    expect(configSet(4, 10).equals(configSet(5, 10))).toBe(false)
  })

  it("merges the contexts of configs with the same state and alternative", () => {
    const set = new ATNConfigSet(true)
    const s = state(1)
    set.add({ state: s, alt: 0, context: context(2), reachesIntoOuterContext: 0 }, new Map())
    set.add({ state: s, alt: 0, context: context(3), reachesIntoOuterContext: 1 }, new Map())
    set.add({ state: s, alt: 1, context: context(3), reachesIntoOuterContext: 0 }, new Map())
    expect(set.size).toBe(2)
    expect(set.elements[0].context.returnStates.map(e => e.stateNumber)).toEqual([2, 3])
    expect(set.elements[0].reachesIntoOuterContext).toBe(1)
  })
})

describe("PredictionContext", () => {
  it("compares contexts by content", () => {
    expect(context(1, 2).equals(context(1, 2))).toBe(true)
    expect(context(1, 2).equals(context(2, 1))).toBe(false)
    expect(context(1, 2).equals(context(2))).toBe(false)
  })

  it("merges stacks which share their top entry into a single entry", () => {
    const merged = mergeContexts(context(1, 3), context(2, 3), false, new Map())
    expect(merged.returnStates.map(e => e.stateNumber)).toEqual([3])
    expect(merged.parents[0]!.returnStates.map(e => e.stateNumber)).toEqual([1, 2])
  })

  it("keeps the bottom of the stack as an own entry with the full context", () => {
    const merged = mergeContexts(context(1), EMPTY_CONTEXT, false, new Map())
    expect(merged.returnStates.map(e => e.stateNumber)).toEqual([1, EMPTY_CONTEXT.returnStates[0].stateNumber])
    expect(merged.hasEmptyPath()).toBe(true)
    expect(merged.isEmpty()).toBe(false)
  })

  it("lets the bottom of the stack absorb any context without the full context", () => {
    expect(mergeContexts(context(1), EMPTY_CONTEXT, true, new Map())).toBe(EMPTY_CONTEXT)
    expect(mergeContexts(EMPTY_CONTEXT, context(1), true, new Map())).toBe(EMPTY_CONTEXT)
  })
})
