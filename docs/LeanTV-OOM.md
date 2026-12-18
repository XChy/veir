# Migrating LeanTV to VeIR allocation exhaustion

Update the event decoder and the VeIR revision together. In the old
`LeanTV/Semantics/CTree.lean`, the pattern `.vis (.inr _) _` also matches
the new OOM event. Leaving that pattern in `undefined` lets a fragmented
source layout justify an unrelated target return.

## Execution and traces

VeIR's closed `Tree` has effects `ErrorE ⊕ₑ (UBE ⊕ₑ OOME)`. A `FunctionTree`
adds `CallE` on the left. After calls are resolved, decode the terminals as follows.

| Closed tree node | Interp outcome | LeanTV execution predicate |
| --- | --- | --- |
| `.vis (.inl _) _` | `.fail op` | `unsupported` |
| `.vis (.inr (.inl _)) _` | `.ub op` | `undefined` |
| `.vis (.inr (.inr _)) _` | `.oom op` | new `exhausted` |

Add `exhausted : State → Prop` to `Execution` and `oom (trace : List Event)`
to `Behavior`. In `Execution.behaviors`, give it the clause

```lean
| .oom trace => ∃ t, e.Reaches s trace t ∧ e.exhausted t
```

OOM is terminal and supported. It produces one behavior even when no legal
placement exists. Preserve the trace through the last observable event.
Do not add a step after OOM or drop an exhausted path from the behavior set.
Include `Veir.oom` in terminal, reduction, decomposition and interpreter-lifting
lemmas. Generic interpreters lifting `Interp` need `[OOME -< E]`.

## Refinement

Keep the existing universal target and existential source quantifiers.
Source UB still permits any target. A target that runs out of memory may
stop after any matching source trace prefix. For a finite source trace,
the target OOM trace must be its prefix. For a reactive source, compare
against the corresponding initial segment. A source OOM can match only
target OOM. In LeanTV's current closed trees `Event = Empty`, so the only
possible OOM trace is `[]`. The additional target rule then reduces to
`| _, .oom [] => True`. Keep existing return, divergence and support checks.

Use the same relation for validation and counterexamples. Reprove reflexivity,
transitivity and the trace-prefix lemmas. Preserve the existing function
boundary memory observation for normal returns. This relation deliberately
does not guarantee that an optimization preserves resource availability.

VeIR's `Interp.isRefinedBy` compares terminal outcomes. The function-level
CTree relation uses `FunctionTree.sim` with **target first**. Its `cutOOM`
conversion is internal to simulation. It retains calls before exhaustion
and uses the existing universal target choice rule to discharge the cut.
LeanTV should observe the original execution tree with its explicit OOM event.

## Allocation proofs

- In `Principles/Decompose/Allocation.lean`, replace `MayRunOut` with
  `OutOfMemory` and the `none` continuation with `Veir.oom`.
  `AllocationCut.no_oom` no longer follows from `Supported`. In behavior
  inversion, account for OOM explicitly or supply a placement witness.
- Use `MemoryState.not_outOfMemory_of_canPlace`, `AllocC.none_iff` and
  `AllocC.isSome_of_canPlace` to reason about choices. A failed bump
  placement says nothing about lower gaps.
- In `Semantics/Memory/Allocation.lean`, replace proofs that derive failure
  from `nextBase` overflow with `alloc_oom_iff` and `alloc_exists_iff`
  for size-checked requests. Use `alloc_spec`, `place_fresh`,
  `place_preserves_object`, `place_preserves_access` and `place_byte`
  for successful allocations. Oversized LLVM objects still cause UB.

## Regression checks

1. A high first allocation and a second allocation in a lower gap both succeed.
2. A source with just return 0 and OOM cannot justify target return 42.
3. Source return 0 permits target OOM after the same prefix. A target with
   both OOM and return 42 still has to justify return 42.
4. OOM is supported, has no UB behavior and cannot continue. Malformed
   operations still fail. An OOM after an unmatched call must not erase the call.
5. Rebuild and audit proofs and counterexamples against the new semantics.
