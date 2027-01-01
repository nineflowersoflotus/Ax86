# Bully steering: direct binary verification milestone

## Source identity and scope

- Ax86 base: `12053efd9388fad4f4bc34f6e7b895bd1595506b1fe2623c8cb21964b1dd450e`.
- Research base: `3acaba7f4af6422ae09cf85918a9cd1f49fac4f3b0bfbeb8bf2a4e6d6836aecb`.
- The research repository contains `lean/SteeringAmplification.lean`, `lean/PeriodicSteering.lean`, `lean/LinearImpulse.lean`. The provided PeriodicSteering.zip and SteeringContactImpulse.zip additionally supply contact geometry, contact impulse and zigzag acceleration proofs and explanatory reports. These Mathlib files were inspected, not imported or rebuilt in the lightweight Ax86 project.
- The user supplied **Bully.exe**. Independently hashed here: SHA-256 `457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b`, PE32/i386, preferred image base `0x00400000`. No executable was run or included in the archive.
- Independently matched 1,608 annotated instruction rows from the research repository's steering listing, 1,608 from the attached periodic listing (duplicate evidence), and 4,843 from the three attached contact listings against this exact executable, with zero mismatches. These matches certify byte provenance, not the decompilation or the mathematical specifications.
- `tests/fixtures/bully_steering.json` contains the eight selected file-backed virtual-address ranges extracted from this image. `tests/bully_bytes.py` checks the Lean definitions against the fixture, SHA-256, PE identity, section bounds and raw bytes if supplied the image. CI verifies the fixture without requiring the proprietary executable.

## Selected fragments

| VA (exclusive end) | Instruction bytes | Machine obligations |
|---|---|---|
| 6138D5–6138EB | d9ee d8d1 83c408 dfe0 ddd9 d85c246c f6c405 dfe0 7a63 | Compare zero vs first axis read; capture first status, compare zero vs lateral; parity branch uses first result; second status remains in AX |
| 6138EB–6138FC / 61394E–61395F | f6c441 896c2410 7408 c744241001000000 | TEST second status C0/C3; default EBP=-1, select +1 for nonnegative lateral |
| 613922–61394E | d9442424 d9e8 dee1 dec9 dc0d500d9000 d95c2424 d9442424 d9e1 d95c2424 d9442424 d95c2424 db442420 eb61 | forward coefficient path; jump to common tail |
| 613985–6139AF | d9442424 d9e8 dee1 dec9 dc0df8169300 d95c2424 d9442424 d9e1 d95c2424 d9442424 d95c2424 db442420 | backward coefficient path |
| 6139AF–6139BE | d84c2424 83c410 d844246c d95c246c | sign times absolute adjustment, adjust ESP, add lateral, binary32 store |
| 900D50 | 000000403333e33f | double 5033165/8388608 |
| 9316F8 | 0000000000001a40 | double 13/2 |

The first entry is directly after the first axis-17 call. The second pair of arithmetic entries occurs directly after the second call. They are **separate machine-execution contracts**; no mocked transition between them is claimed as executable semantics. For the selector proof, ESP is 0x100000 with pending axis-call cleanup, EBP=-1, ST(0) is ±1/2, and the lateral store is at entry ESP+0x74. For the adjustment proof, entry ESP is 0x100000 (normalized independently for this fragment); the sign integer, absolute projection and effective lateral are respectively [ESP+0x20], [ESP+0x24], [ESP+0x7c]. The proof covers both lateral signs and magnitudes 1/4 and 1/2, second axis read ±1/2, absolute projection 1/2, consistent branch and sign, and CW=0x037f (64-bit precision, nearest-even). Other initial x87 registers are empty, with TOP=0. All required memory is mapped, code and constants disjoint from local memory. The stack address is a chosen proof-fixture value, not an observed game's runtime ESP.

The actual sequence evaluates `1-|f|`, multiplies by the second axis read, multiplies by the literal double coefficient, stores to binary32, takes absolute value, stores/reloads, loads the sign with FILD, multiplies and adds x, and stores binary32 at the adjusted address. No real-number or host float arithmetic is substituted in the interpreter.

## Mathematical refinement

All numbers in the theorem are exact signed integer multiples of 2^-25. The two coefficient values are exactly verified in this representation, and `input_refinement` proves the values of the machine entry fields. The ideal expression specializes `Bully.Physics.Steering.adjusted` from the research repository, with |y|=|f|=1/2. The first binary32 adjustment store is exact (`exact_adjustment`); the final store may round. For magnitude |x|:

| Lateral magnitude | forward stored bit pattern (positive x) | backward stored bit pattern | absolute error forward | absolute error backward |
|---|---|---|---|---|---|
| 1/4 | 0x3ecccccd | 0x3ff00000 | 0 | 0 |
| 1/2 | 0x3f266666 | 0x40080000 | 2^-25 | 0 |

Negative x has the sign bit set and the same magnitude. For 1/2 the ideal forward numerator is 21810381 and stored numerator 21810380. For 1/4 the ideal and stored numerator is 13421773. Backward numerators are 62914560 and 71303168. The maximum error is 2^-25; the two computed stored magnitudes are strictly ordered.

The main theorem `backward_adjusted_amplification` proves two successful machine runs, reads their actual final binary32 words, establishes exact grid representations, and proves strict inequality of the represented magnitudes. `gridValue_unique` shows the representation cannot assert two different numbers for the same value on a grid. `strict_gap` is a reusable transfer lemma for bounded numerical errors. These proofs establish a nontrivial precursor of the existing `bully_raw` theorem, not the full theorem about signed power. Monotonicity of a real power alone cannot justify monotonicity of the rounded executable helper.

## Dependency matrix (audited hypotheses)

| Existing mathematical result | Machine obligations, evidence and fields | Status |
|---|---|---|
| SteeringAmplification.sign_preserved, magnitude, backward_steering_amplification, bully_raw | Dead zone at 613825–613858, actor type [ESI+1310], gate call 50DF50, axis16/18 selection 613878–6138CA, both axis17 reads at 6138D0 and 61391D/613980, dot helper 414640 and vector 9E33D0; x sign selection, coefficients and absolute adjustment as above | Actual selector, sign assignment and pre-power arithmetic verified for the finite sample family. Need prove active path, stable axis reads, dot projection, arbitrary magnitudes and calling contracts. |
| SteeringAmplification.clipped_iff, saturation_example | 6139E5 dd05f0169300 loads exponent 16022241/8388608, call 6139EB e880912400 -> 85CB70, final signed raw store 6139FC d95c246c; smoothing/clip through 613AF5 d9978c000000 | Power, sign restoration, and clipping not proved by this update. Need x87/SSE library implementation and its error bounds, and zero older steering where required. |
| PeriodicSteering.invariant, block_closed, periodic_orbit, attracts, backward_periodic, first_saturation_exact, variable_bound, variable_convergence, phase_peak | Controller EDI+2c bounded base and [C1A9A4] timestep at 613A63–613AA5, reversal flags EDI+A0, EDI+8c previous state at 613AA9–613ABF, clip 613AC3–613AF5; angle via call 613AFB e860992400 and EDI+70 at 613B13 d84f70 | Real recurrence assumes stable target, common weight or bounded variable weights, positive interval length, no intervening writes/resets. Need exact affine recurrence with x87/float roundoff, positive weight proof, clip and scheduler composition. |
| ContactGeometry.contact_velocity, flat_frame, flat_wheel_orthonormal, coordinate_norm, reflected_rotation | EDI controller, ESI body; axes accessors 4154A0/4736F0, retained normal [P+175C..1764], angular velocity [P+130..138], contact angle stored at 613B16 d95c2418; solver calls 6146DC e8ff83ffff, 614A3F e89c80ffff and 614BDE e8fd7effff | Need trig/sqrt/division, orthogonality/flatness conditions, stale-normal and aliasing checks, snapshot of body orientation and precise rounding bounds. Real orthogonality not automatically true of rounded axes. |
| ContactImpulse.lateral_opposes, saturation_bound, corrected_bound, effective_bound, linear_bound, horizontal_acceleration | Solver at 60CAE0; cross helper at 60CB30 e8fb7be0ff, radius calculation 60CBEC..60CDD1, two caps 60CF28..60D05E, body [P+1D5C], controller [C+58,+5C,+60,+64,+68], correction comparison 60D09A d89e5c1d0000, reciprocal mass/effective mass at 60D43F def3, impulse call 60D4AE e82dd3e5ff | Not yet verified. Need finite/nonnegative radius and scales, unbraked branch, ordering, exact comparison semantics, zero fallback, rounding margins, runtime parameter and aliasing validation. |
| LinearImpulse.impulse_acceleration, impulse_acceleration_sq | 46A7E9 d98658010000 loads body mass, 46A7F1 def1 reciprocal, stores product 46A804 d95c2404 / 46A811 d95c2408 and writes 46A82A d99e24010000 / 46A83A d99e28010000 to [ESI+124,+128] | Verify division and separate binary32 rounding of reciprocal, products and sums. Then use error bounds on norm-squared delta rather than equating floating and real updates. |
| ZigzagAcceleration.advance_delta, two_updates, steering_update_delta, periodic_wheel_delta, alternating_pair, positive_pair, no_universal_strict_gain | Ordered front/rear contacts above; damping stores 614FCD d91b and 614FD4 d95b04; secondary 88A48E d918 and 88A495 d95804; drag gate 469BB4, stores 469B1A/469B28/469B34; position updates 469901 d98624010000 and 469926 d98628010000 | Require post-front angular velocity, second sampling, scheduler order, damping and rounding contracts, reachable initial conditions. No unconditional speed advantage or global bound follows from steering amplification alone. |

Addresses and selected encodings checked using supplied image and the cited source listings. For full bytes and larger dependency neighborhoods, use the pinned research repository or the supplied contact archives; the ZIP intentionally includes only verification fixture ranges actually exercised.

## Trusted components and remaining boundaries

- Lean kernel and toolchain; compilation executes proof checking. The relevant theorem dependencies are standard Lean foundations (propext, Quot.sound and, where indicated, Classical.choice). No new unproved postulates.
- The PE extraction script and SHA-256 implementation are not formally verified. They tie the selected fixture to the uploaded executable as an independent reproducibility check, not a Lean theorem that SHA-256 implies memory identity.
- Ax86 models flat mapped memory, 32-bit addressing, x87 enabled, and no pending unmasked exception. Unsupported exceptional paths stop with explicit model errors, not full IA-32 trap/state-delivery semantics. Subnormals, NaN/infinity arithmetic, extreme exponent behavior, division and transcendental instructions are not supported to their full architectural extent. New FLD m64 and FILD m32 load exact finite normal/zero or integer values; FSTP ST(i) only commits for supported finite source data. No new arbitrary status fallback is used.
- Arbitrary initial memory and aliasing, arbitrary inputs and complete FPU state, controller/environment call contracts, power helper, and periodic recurrence remain unverified. Proof of the actual uploaded bytes is limited to the selected fragment under explicit initial conditions.
- The general encoding grammar and sequence certificates are independent of parser implementation but scoped to the listed encoding forms. They do not certify all x86 encodings.

## Reproduction

Using the repository's pinned Lean 4.19.0 and a native x86-64 Linux host with GCC and Python 3:

```sh
lake build
python3 -m pip install unicorn==2.1.4
python3 tests/differential.py
python3 tests/x87.py
python3 tests/bully_bytes.py /path/to/Bully.exe
python3 tests/steering.py
```

The executable path is optional for CI: without it the fixture still must match the Lean bytes. The new hardware comparison covers both branches, four rounding modes, all three valid precision settings, test vectors including the proved samples, and deterministic random finite normal inputs. The oracle generates input bit patterns using Python, but computes the outputs using native x87 inline assembly and actual pop-opcode bytes. It compares binary32 results, sticky low status and normalized TOP. It does not certify the unsupported exceptional cases or the whole CPU.

Main implementation priorities: prove arbitrary finite adjustment with explicit margins and memory footprint; verify axis-read/dot contracts; verify signed power and smoothing/clipping with numerical error propagation; implement correct x87 division (especially reciprocal mass), square root and non-pop destination-ST(i) arithmetic; then establish the actual velocity update and contact composition.

## Verification results

Baseline `lake build` passed on pinned Lean 4.19.0. The updated `lake build` passed (39 Lake jobs). Existing 2,697 IA-32 Unicorn cases and 1,776 native x87 cases passed; the new 576 steering cases passed, and all selected instruction and coefficient ranges matched the uploaded PE. New compile-time regression cases cover truncated and unsupported encodings, missing memory, empty FPU stack, signed zero, special double values and integer extremes. The proof-placeholder scan passed. The GitHub Actions workflow is updated, but has not run remotely for this uncommitted ZIP.

Architectural reference: [Intel SDM Volume 2A, instruction descriptions FCOM, FILD, FLD, FLD1/FLDZ, FMUL, FSTP, FSUBRP](https://cdrdv2-public.intel.com/843847/253666-sdm-vol-2a-dec-24.pdf) and [Vol. 2D Table B-39, floating-point instruction encodings](https://cdrdv2-public.intel.com/782156/325383-sdm-vol-2abcd.pdf#page=2488). The integer TEST and MOV forms follow the corresponding Volume 2 instruction definitions. Native x87 comparisons provide an independent check on the arithmetic paths.

Attachment identities: PeriodicSteering.zip SHA-256 `4c91570c3b2d8fc93cd05e549d79ee353565904af365e477a39b080b44d137ca`; SteeringContactImpulse.zip SHA-256 `fb9837a87557b2ceb3ed810da90b04ecfa3b386ea7fcd2684603d96c08534b84`.
