# Update 11 · From linked code to scheduled execution

Base commit `03949530de0fefcd4100699903b0f679372952e124dc500bd63e6d86b72898ee`.
Extract the update at the repository root. No deletions or toolchain changes are required.

## Results and evidence

| Check | Result | Evidence |
| --- | --- | --- |
| Lean 4.19.0 and isolated Mathlib v4.19.0 | Root tests and integration built locally | [Build and theorem dependencies](11/build.log) |
| GCC 14.2.0, GNU ld 2.44, linked ELF32 | 9/9 builds, 7 distinct layouts | [Live matrix](11/matrix.json), [comparison](11/comparison.json) |
| Regression and differential checks | 2,968 instruction cases, 173 function cases, 3,504 native x87 cases, 672 steering cases | [Test output](11/tests.log) |
| Local PE32 image | SHA-256 and 15 fixture ranges totaling 427 bytes matched | [Image checks](11/pe.log), [site report](11/impulse.json) |
| Size and timing sample | Linux process startup included. Concurrent workloads can affect timing | [Benchmark](11/bench.json) |

The comparison matched all nine ELF digests to the baseline run, which verified five builds and three distinct layouts. The new templates change the contracts. In particular, the common fill postcondition allows EAX as scratch because the unrolled program uses it. The original stronger Fill proof and the original CallPair proof remain in the project. These measurements describe three small programs with known families of implementations. They give no estimate of coverage for arbitrary programs.

## Milestones and limits

1. **Compiler variability and loops.** The untrusted proposer computes dominators and a back edge, counts candidate stores and proposes a countdown invariant. Lean checks each step, branch, write, frame, termination rank and return. The rule supports a single natural loop with one latch and one or two descending stores. The input requires a mapped array, a bounded count below 2^30, separation from code and the return word, and the requested return target. The result includes EDX zero, array element i equal to i, the memory frame, preserved registers except EAX, EDX and ESP, restored ESP plus four, preserved FPU and the return PC. The default test target is 0x3000. Fuel limits proof expansion, while the checked rank supports input-dependent iterations.
2. **Call summaries and arithmetic.** PairFamily verifies a movable direct caller of the ECX+1 callee at 0x1000. Both INC and ADD produce the required result with their own carry behavior. The postcondition gives EAX equal to the initial ECX plus two modulo 2^32, the ABI guarantee and a one-word scratch frame. Term.norm_ok proves a small word simplifier correct and Delta.exactStep connects four register updates to dispatch. Summary selection and invariant synthesis are specific to these families. Unknown shapes fail closed.
3. **Independent encoding rules.** Twelve additional grammar constructors cover the new CMP forms at absolute disp32, selected LEA forms including CS-prefixed padding, register tests, transfers and arithmetic. Encoding.decode preserves arbitrary trailing bytes. The converse decoder_sound requires Covered. The CLI emits EncodedSequence derivations for recognized runs of up to 64 discovered sites in total, splitting across gaps. All seven layouts have such proofs. Unsupported grammars can still use the original site-certificate path. The checker rejects empty verification specifications. Treat every Lean specification or replay file as trusted executable input.
4. **File checks.** Image parses a restricted preferred-base PE32, i386 ELF32 executable or flat byte array. It accepts up to 1,024 table entries and checks nonoverlapping mappings. Image.fetch_file transfers checked executable bytes to an initial fetch under the loaded-memory hypothesis. CLI verify and certify run the Lean checker against the supplied file. Use check with --image to repeat that comparison. It checks the image entry and listed bytes. SHA-256 identity is checked separately. Relocation, imports, runtime patching, OS loader equivalence and page permissions remain external.
5. **Scheduled impulse.** The [site certificate](11/Impulse.lean) connects the extracted bytes to the first 87 bytes of the impulse fixture. The additional contiguous comparison checks the exact premise used by image_acceleration. Starting at 0x0046A7E9, the 19 instructions load mass from ESI+0x158, divide one by mass, store and reload the binary32 reciprocal, scale three components from ESP+0xC0 through ESP+0xC8, then update the two horizontal fields at ESI+0x124 and ESI+0x128. Execution stops at 0x0046A840 before the vertical velocity update. Every modeled schedule of undefined integer flag choices reaches that PC with unchanged GPRs and memory preserved outside four scratch words and two velocity fields.
6. **Damping.** Power.runtime_entry composes either caller's two loads and CALL with the CMP and JE at 0x0085CB70 and 0x0085CB77. A zero word at 0x020EACC0 in post-CALL memory selects 0x0085CBAB. Otherwise the PC becomes 0x0085CB79. The proof preserves the two x87 arguments and the return word. Power.routed_decay covers the inline caller at 0x00614FA4. It requires timestep at least one, a return and approximation contract for the selected suffix, the returned-value and tail certificates, and a nonnegative stored multiplier. Strict decay requires the theorem's explicit error margin. Execution of the runtime suffix and its numerical accuracy remain open.

## Numerical claim and trust

For the checked PE block, image_acceleration uses the ideal impulse velocity u = v + J / mass. Given the component budgets X and Y from ImpulseError, the sufficient condition is

    speed(u) > speed(v) + sqrt(X² + Y²).

The reverse triangle inequality then gives a strict speed increase for the actual stored horizontal velocity. The budgets include precision-control and binary32 rounding. HorizontalInput specifies initial reads, a positive normal mass, two free stack slots, the ready x87 configuration, nearest-even rounding, precision, finite-range and packing certificates, mapped scratch space and separation. The proof constructs the four intermediate memories and propagates the code through the stores. The theorem also assumes the parsed executable bytes are loaded. The regression fixture with mass three instantiates HorizontalInput. It does not establish that the gain margin holds in a game trace.

The executable used locally had SHA-256 `457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b`. The executable is excluded. File I/O, native execution of the checkers, the digest tool, the correspondence of the modeled ISA to hardware and the environmental hypotheses are part of the trust boundary. The main numerical results use propext, Classical.choice, Quot.sound and Lean.ofReduceBool. The last dependency requires trust in Lean native evaluation. The decoder audit lists only the first three. The build log includes exact statements and dependencies. The workflows were exercised locally. Hosted CI requires publication.

## Reproduction

Use a Linux x86 host with Lean and Lake from lean-toolchain, Python 3.10 or later, Unicorn 2.1.4, GCC with -m32 support and GNU binutils. Run from the Ax86 root. The integration script can use an existing Mathlib v4.19.0 checkout through MATHLIB_DIR.

```sh
set -eu
lake build
bash integration/build.sh
lake env lean docs/11/Audit.lean
lake env lean docs/11/Impulse.lean
(cd integration && lake env lean ../docs/11/MathAudit.lean)
python3 tests/layouts.py
python3 tests/differential.py
python3 tests/engine.py
python3 tests/x87.py
python3 tests/steering.py
python3 tests/bully_bytes.py
python3 tests/bully_bytes.py --velocity
python3 tools/compiler_matrix.py --strict > /tmp/ax86-matrix.json
python3 tools/bench.py > /tmp/ax86-bench.json
```

The layout regression uses recorded linked text. The engine suite and live matrix compile C locally, so compiler changes may produce different layouts. For a private copy of the matching PE, set BULLY_EXE to its path and run the following.

```sh
python3 tests/bully_bytes.py "$BULLY_EXE"
python3 tests/bully_bytes.py --velocity "$BULLY_EXE"
python3 tools/ax86.py check docs/11/Impulse.lean --image "$BULLY_EXE"
tmp=$(mktemp -d)
python3 tools/ax86.py verify "$BULLY_EXE" --function 0x46a7f1 --stop-at 0x46a7fb \
  --spec tests/Inverse.lean.in --output "$tmp/Inverse.lean"
python3 tools/ax86.py certify "$BULLY_EXE" --function 0x46a7e9 --stop-at 0x46a840 \
  --output "$tmp/Sites.lean"
```

The three-site inverse invocation generates a functional proof. The 19-site invocation certifies decoding. The corresponding functional and numerical proof lives in integration/Acceleration.lean.

## Next experiments

* Prove a concrete positive-margin instance, then derive the margin from a verified contact impulse and controller path. Establish reachability of the entry state.
* Discharge the power suffix one route at a time, starting with the zero-selector branch. Bound its error against the actual coefficient and timestep.
* Test new compiler versions and unseen functions. Extend register allocation, invariant selection, callee lookup and independent encoding coverage while reporting unsupported layouts separately.
