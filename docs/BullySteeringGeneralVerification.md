# Update 05 — symbolic steering tail and exact rounding bounds

## Baseline and identity

- Ax86 base: `448631dca5e04e125bdd2ea6f7cbe3559c5e904d9a68fa9fe8eb063379a8fe96` (Update 04).
- Research base: `3acaba7f4af6422ae09cf85918a9cd1f49fac4f3b0bfbeb8bf2a4e6d6836aecb`.
- Pinned Lean toolchain: Lean 4.19.0, unchanged.
- The supplied PE32 Bully.exe has SHA-256
  `457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b`.
  The existing fixture and provenance test independently check the 8 selected
  ranges (173 instruction/constant bytes) against the supplied file.
  The executable is not included in the update.
- The prior development archive and GitHub baseline were inspected. See
  [BullySteeringVerification.md](BullySteeringVerification.md) for the original
  source audit, exact coefficients, branch listings, provenance and full
  hypothesis-to-assembly dependency matrix. This report records the changes in
  proof status, not a claim that all those hypotheses are now discharged.

## Authentic symbolic target

| VA | Bytes | Instruction | Verified effect |
|---|---|---|---|
| 006139AF | D8 4C 24 24 | FMUL dword ptr [ESP+24h] | multiply ST(0) by widened adjustment |
| 006139B3 | 83 C4 10 | ADD ESP,10h | entry ESP plus 16, modulo 2^32 |
| 006139B6 | D8 44 24 6C | FADD dword ptr [ESP+6Ch] | add widened original lateral value |
| 006139BA | D9 5C 24 6C | FSTP dword ptr [ESP+6Ch] | binary32 rounding, store, pop |

Exclusive end: 006139BE. Both paths in Update 04 join at 006139AF. At entry,
the lateral word is at ESP+7Ch. It is both an input and output; the addition
reads it before the store. No disjointness is required between the two input
words beyond what their addresses already imply. The output four-byte
footprint must be separated from the authenticated instruction bytes (including
32-bit wraparound).

`steering_execution_general` quantifies over arbitrary initial State and
CommonNumerics witnesses. It proves actual fetch/decode/dispatch via
`runFuel 4`, final EIP and ESP, preservation of all other GPRs and x87
control, TOP increment, logical ST(i)=old ST(i+1) for i != 7, empty ST(7),
the exact binary32 output, byte-wise memory frame, and code preservation.
It does not preserve EFLAGS (ADD changes them). Pending unmasked exceptions
must be absent and PE masked; all operands must be supported finite values.
Precision must be a valid setting. The numerical witnesses assert successful
pure widening/finite decoding and three pure rounding/packing operations, not
a machine execution result. ESP, TOP, other GPR values, stack entries and
unrelated memory are symbolic. There is no input enumeration in this theorem.

The resulting output is the destination-format rounding of the intermediate
x87-rounded sum of the widened lateral value and the x87-rounded product of
the live ST(0) and widened adjustment. It is not an assertion that the entire
steering coefficient expression is exact. In particular, this proof starts
after the adjustment and sign selection have been computed.

`common_decode_exact` checks the concrete packet sequence.
`FetchCertificate.fetch_ok` establishes that incremental fetch succeeds from
symbolic memory, including each truncated prefix and the final packet. This
certificate is a check against the executable decoder, not a new independent
grammar. Update 04's separate `EncodedSequence` and
`verified_block_decoding` still establish independent encoding checks.

## Reusable numerical refinement

`quantum x p = 2^(leading(x.mant)+1-p)` measures one rounding quantum
in units of the exact integer mantissa's binary exponent. Rounded mantissas
are integer multiples of that quantum. `roundedMantissa_nearest` bounds
twice the absolute mantissa error by the quantum; `roundedMantissa_directed`
bounds the error strictly below one quantum for every rounding mode.
`quantize_grid` connects that grid to the actual executable quantizer,
including carry renormalization, when the nonzero input is wide enough
that the quantizer does not left-pad. `quantize_nearest_bound` transfers the
half-quantum bound to the quantizer fields.

`asSingle_value` decodes a successful normalized binary32 pack exactly.
The pack was rewritten using explicit sign/exponent/fraction fields instead of
addition of the sign word and an integer payload. For the supported normal
range this directly describes the format; prior and new tests exercise the
interpreter after this change. No general equivalence theorem for arbitrary
malformed Quantized structures is asserted. `asExtended_fields` establishes
the packed extended fields under explicit significand and exponent guards.

`single_nearest_refinement` connects actual packed binary32 bits to a
signed integer on the original input dyadic's exponent grid and proves the
half-quantum bound. Its assumptions exclude zero, too-narrow mantissas,
subnormal results, invalid normal significands, overflow and non-nearest RC.
`steering_store_refinement` applies it to the binary32 word written by
the actual four-instruction execution; the CommonPostcondition connects that
word to the output memory address. If the exact signed x87 sum mantissa is M,
the final binary32 value is v * 2^e with

    2 * |v - M| <= quantum(sum, 24).

This bounds the final memory-store rounding **relative to the already rounded
x87 sum**, not total deviation from the ideal real steering expression. The
intermediate multiplication/addition roundings and the earlier coefficient
path still require error propagation. `add_error`, `abs_error`, the existing
`compose_error` and `strict_gap` supply reusable integer-grid tools. Strict
amplification transfers only when the ideal gap exceeds the combined error
budgets; zero inputs and near-threshold inputs cannot be treated as uniformly
strict. No largest admissible domain has been proved.

## Execution infrastructure

- `BlockContract`, `runFuel_append`, `BlockContract.comp`: relational
  entry/exit contracts, sequential composition and an explicit bridge
  obligation. `common_block_contract` packages the authentic tail for reuse.
- `Memory.Away32`, `Memory.hasBytes_frame`, `Memory.write32_exists`:
  byte-level separation, code frame and mapped store existence.
- `tick_dispatch`: separation between fetch and instruction execution.
- `calculate_top`, `mem_transfer`, `double_transfer`, `readSingle_of`,
  `store_transfer`: symbolic x87 transfer lemmas for the existing supported
  arithmetic, loads and stores; `roundedTop_frame`, pop indexing and readiness
  support arbitrary logical stack contents.
- The arithmetic model itself is the existing model for add, mul, sub, subr;
  no new x87 opcode or exception behavior is claimed in this update.

## Updated dependency matrix

| Research theorem / hypothesis | Machine evidence | Update 05 status |
|---|---|---|
| SteeringAmplification: sign and coefficient selection | 6138D5–6138EB, 6138EB–6138FC / 61394E–61395F | Prior finite selector/sign proof retained. General comparison, branch and external axis-read contracts remain. |
| SteeringAmplification: exact constants kf, kb and absolute projection adjustment | 613922–61394E / 613985–6139AF, literals 900D50 and 9316F8 | Prior finite proofs and decoding retained; general prefix must establish CommonNumerics and the intermediate rounding margins. Coefficients are 5033165/8388608 and 13/2, not rounded decimals. |
| SteeringAmplification: lateral addition and sign times adjustment | 6139AF–6139BE; [entry ESP+24h], [entry ESP+7Ch] | Arbitrary admissible state execution and actual binary32 output/store-rounding theorem completed. The sign and adjustment are entry inputs, not proved derived from original controller inputs. |
| SteeringAmplification: raw power, strict amplification, clip/saturation | exponent at 6139E5, helper call 6139EB -> 85CB70, clip through 613AF5 | No new power or clipping proof. Need full pre-power error budgets, helper and comparison threshold proof, then mathematical theorem application. |
| PeriodicSteering: invariant, closed recurrence, attraction, phase peak | 613A63–613AF5, controller EDI+8C, time and reversal fields | Need rounded recurrence and clip contract, stable target, scheduling/loop contracts. |
| ContactGeometry and ContactImpulse: orthogonality, dot/cross products, effective mass, saturation | 60CAE0 solver, 60CB30 cross helper, 60CF28–60D05E caps, 60D43F division | Need provenance and refinement of normals, vector operations, sqrt, division, caps and rounded effective-mass bounds. No new contact fragment proved. |
| LinearImpulse: impulse acceleration and squared speed | 46A7E9–46A83A, writes [ESI+124h], [ESI+128h] | Need division and separate rounded product/sum contracts; then derive error-tolerant vector update and apply original theorem. |
| ZigzagAcceleration / maximum speed | Contact scheduling, damping 614FCD/614FD4 and 88A48E/88A495, drag and velocity writers | Need full velocity-writer closure, update ordering, damping conditions, pointer provenance, bounds and global invariant. No maximum-speed theorem claimed. |

The original research Lean files (SteeringAmplification.lean,
PeriodicSteering.lean, LinearImpulse.lean) depend on Mathlib; the attached
contact and periodic proofs add further theorems. They were inspected but
not imported or compiled in Ax86's Std-only project. Direct application of
`Bully.Physics.Steering.bully_raw` is not completed: it concerns real signed
power after the adjustment, whereas this theorem concerns the actual
pre-power stored word. Adding a dependency alone would not establish the
missing mathematical hypotheses. There is no new untested Mathlib build
configuration or duplicate physics theorem in this archive.

## Trusted components and next obligations

Lean kernel and pinned toolchain, model semantics and flat memory abstraction,
and the unverified PE extraction/hash checker remain trust boundaries. Native
x87 and Unicorn comparisons are regression evidence, not universal proofs.
No full exception delivery, subnormal arithmetic, NaN/infinity arithmetic,
complete division, nonlinear libm helper or instruction-pointer metadata
model is established here. The supplied executable is not executed.

In dependency order:
1. Prove extended-pack numerical error on a common grid, including left
   padding, signed zero and range boundary conditions; propagate product,
   sum and memory-store error through the entire adjustment.
2. Generalize both arithmetic prefixes, derive their CommonNumerics witnesses
   from machine inputs, and compose with common_block_contract. Generalize
   selector and sign, then supply external calls and controller state contracts.
3. Establish numeric margins over a specified domain; verify the power helper,
   clipping and smoothing; introduce and compile a separate pinned Mathlib
   integration project and apply the original physics theorem under discharged
   hypotheses.
4. Extend to contact impulse and velocity update, then scheduler/damping and
   the global speed invariant.

## Reproduction

Extract this update into the exact base repository root. Run on a native
x86-64 Linux host with GCC, Python and the pinned Lean toolchain:

```sh
lake build
python3 -m pip install unicorn==2.1.4
python3 tests/differential.py
python3 tests/x87.py
python3 tests/bully_bytes.py /path/to/Bully.exe
python3 tests/steering.py
```

The executable argument may be omitted for fixture-only CI. Existing CI
already runs all these tests (without the proprietary binary) and the proof
placeholder scan; no workflow changes are necessary.


## Executed verification results

A fresh copy of the exact baseline ZIP was overlaid with the changed source
files. On that clean tree, the actual pinned Lean 4.19.0 `lake build`
completed successfully (43 Lake jobs), including all compile-time regression
tests. The baseline itself was also built successfully before modifications.

- Unicorn differential test: 2,697 cases passed.
- Native x87 differential test: 1,776 cases passed.
- Native steering x87 differential test: 576 cases passed.
- All 8 Lean byte ranges (173 bytes) matched the fixture; SHA-256 and all ranges
  verified against the supplied PE32.
- Eight new compile-time regression cases: tie-even with both parities,
  renormalization carry, directed rounding in both signs, and an authentic
  four-instruction tail with nonzero GPR contents, TOP wraparound, live
  neighboring stack value and an adjacent-memory frame check.
- Proof-placeholder scan: passed.

Principal `#print axioms` output from the clean build:
- `steering_execution_general`: propext, Quot.sound.
- `steering_store_refinement` and `single_nearest_refinement`:
  propext, Classical.choice, Lean.ofReduceBool, Quot.sound.
- `quantize_nearest_bound` and `add_error`: propext, Quot.sound.

These are Lean foundational/decision-procedure dependencies, not newly
declared assumptions; no proof placeholder dependency was reported. Remote CI
has not been run on this uncommitted update.

Suggested commit message: `Prove symbolic Bully steering tail and binary32 store rounding bound`.
No files need deletion; README and the pinned toolchain are unchanged.
