# Update 10 — Loops, calls and a checked x87 reciprocal

Apply at the Ax86 repository root. This archive includes Update 09 because main still pointed to `891ba111a6d2aa9321da3af87cbe68eac79c67c8a85d7ff44ed2327cb4860db3` at inspection. The 09 report, logs and coverage table describe the earlier milestone. No files need deletion. See the new [statements](10/statements.txt), [numerical theorem](10/error.txt), [build](10/build.log), [tests](10/test.log) and [integration](10/integration.log).

## What the generator does

* In loop mode, VC.expand follows the graph to a return or a back edge to the entry. A LoopProof must prove the initial invariant and every iteration, with either the actual postcondition or a preserved invariant and strictly smaller natural rank. The engine derives total correctness for arbitrary iteration counts. The Fill example uses EDX.toNat with the original separation and n < 2^30 assumptions. Its template reuses the proved invariant and iteration rule. Automatic invariant discovery remains open.
* Inline mode discovers direct call targets and continuations. The two reported addresses at a CALL are analysis dependencies. Execution enters only the callee. Lean composes the callee with the continuation and checks the return address through the next fetch. VC.chain accepts a reusable summary and the proof needed at the continuation. The CallPair result is EAX = original ECX + 2 modulo 2^32, with stack restoration and callee-saved register preservation. Expansion depth is bounded. Indirect and external calls, arbitrary recursion and nested-loop inference remain open.
* An exclusive stop address cuts a direct fragment. A cut has no inherent semantic meaning. The supplied contract must prove the desired final PC. Missing bytes, failed accesses and exhausted depth cannot discharge the generated obligations. VC.retire adapts concrete tick lemmas under every modeled flag choice.
* Independent encoding rules now include DEC EDX, INC EAX, MOV [ECX+4*EDX],EDX, LEA EAX,[ECX+disp8], CALL rel32 and DE F1. The displacement and call immediates are arbitrary. Fill.encoding, CallPair.encoding and InverseFlow.encoding prove exact byte partitions and yield decoder agreement with arbitrary tails. This is scoped to the listed encodings.

## Binary result

The [PE report](10/inverse.json) records the verified input SHA-256, mappings and proposed packets. The executable is excluded. The [generated proof](10/Inverse.lean) checks the three sites and instantiates the same VC rules as the compiled examples.

| Address | Bytes | Effect |
| --- | --- | --- |
| 0x46A7F1 | DE F1 | FDIVRP ST(1), ST(0) computes 1 / mass and pops |
| 0x46A7F3 | D9 5C 24 10 | FSTP binary32 to ESP + 16 |
| 0x46A7F7 | D9 44 24 10 | FLD the stored word |

InverseFlow.verified requires a configured stack with one over a positive finite nonzero mass, supported exponent range, a normal packed result, a valid store and each instruction's bytes at fetch time. It preserves GPRs, control and memory outside the scratch word. It proves EIP = 0x46A7FB and ST(0) equal to the widened stored word. The proof needs no hypotheses about later products. The scheduled bridge explicitly instantiates these conditions from the existing longer Chain.

The Mathlib theorem inverse_schedule_error uses the existing stronger Entry and Inputs assumptions, including downstream product certificates. Two ordinary setup ticks are followed by three ticks under any flag completion schedule. The actual word l satisfies |value32 l − 1/value32 mass| ≤ invBudget, adding the extended division and binary32 storage error budgets. This is a conditional normal-range result. It does not prove reachability from game startup, nonfinite behavior, or a bound on the entire physics update.

File parsing, hashes and mapping to initial memory remain external. Use trusted Lean templates. The generated inverse and loop proofs use propext, Classical.choice and Quot.sound. The call and Mathlib error proofs additionally use Lean.ofReduceBool. No external solver is trusted.

## Replay

Use the toolchain, GCC and Unicorn setup in Milestone09.md. Generated output paths must be fresh. Each generated file is a standalone module and should be checked separately.

```bash
lake build
python3 tests/engine.py
python3 tests/differential.py
python3 tests/x87.py
python3 tests/steering.py
python3 tests/bully_bytes.py
python3 tests/bully_bytes.py --velocity
bash integration/build.sh
lake env lean tools/Audit10.lean
(cd integration && lake env lean ../docs/10/ErrorAudit.lean)
tmp=$(mktemp -d)
python3 tools/ax86.py verify tests/fill/fill.bin --mode loop --spec tests/fill/Spec.lean.in --output "$tmp/Fill.lean"
python3 tools/ax86.py verify tests/pair/pair.bin --function 0x1004 --mode inline --spec tests/pair/Spec.lean.in --output "$tmp/Pair.lean"
python3 tools/ax86.py check docs/10/Inverse.lean
```

With the matching local image, also run

```bash
python3 tests/bully_bytes.py "$BULLY_EXE"
python3 tests/bully_bytes.py --velocity "$BULLY_EXE"
python3 tools/ax86.py verify "$BULLY_EXE" --function 0x46a7f1 --stop-at 0x46a7fb --spec tests/Inverse.lean.in --output "$tmp/Inverse.lean"
```

The CI engine suite replays ELF32 loop and call proofs and the raw inverse block. Negative tests cover insufficient fuel, altered SIB scale, altered LEA displacement, a split instruction and a changed reload address. The integration script now detaches dependency links before cleaning. A repeat build preserved the root decoder object. Local checks used cached Mathlib v4.19.0. A hosted CI run requires publishing the changes.

Next, infer loop invariants for simple counted loops, introduce summary lookup for non-inlined calls and extend scheduled verification from the reload through the three product stores.
