# Update 07 — horizontal impulse and damping

Apply at Ax86 main `4758737591dc6232fcfeb0d369c03e3ef8833531070b61e350583fec128c0ead`.
Research main inspected at `1cc870208767657bf75d189273c6c3c7e00cd2ace404eb2b9b0c488756750322`.
No removals. No main README change. The supplied PE32 image has SHA-256
`457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b`.
tests/fixtures/velocity.json and VelocityBytes.lean contain all six new ranges
with virtual addresses in the JSON. We compared the file to both fixture sets
without running the executable. The image is excluded from the archive.

## Evidence and arithmetic order

The local listings linear_impulse.asm and shared_vector_scale.asm, reconstructions
contact_solver.c and shared_vector_scale.c, and independent objdump output agree
on the local memory operations. The current research velocity_damping.c also
describes a different drag path at 469B70/469A10. Do not conflate the two.
The physical interpretation of ESI and EBX relies on body layout and caller
evidence. The Lean contracts only assert properties at the actual addresses.

* 46A7E0 allocates B8h bytes, saves ESI and copies ECX to ESI. At 46A7E9
  FLD [ESI+158h], FLD1 and DE F1 calculate 1 / the loaded mass-like value.
  The result is rounded to binary32 at ESP+10h, reloaded, duplicated for X
  and Y and multiplied by the words at ESP+C0h/C4h/C8h. The products are
  individually stored at ESP+4/+8/+Ch. Starting at 46A820 the X increment
  is loaded before X velocity, and Y velocity before the Y increment.
  Writes at 46A82A, 46A83A and 46A84A target ESI+124h/+128h/+12Ch.
  The symbolic horizontal theorem ends before the vertical calculation.
* 614FA4 loads binary64 3FEE666660000000 from 900D40 (15938355/16777216),
  then binary32 [C1A9A4] and calls 85CB70 at 614FB0. Its result passes
  through a binary32 store, reload and store at ESP+10h. That word is
  the effective multiplier of the verified block. 614F54 loads binary64
  3FEFAE1480000000 from 8FFCF8 (4152361/4194304), then the same timestep
  field and helper at 614F60. It passes a rounded stack argument to the
  shared vector helper at 614F73. Neither base establishes the effective
  multiplier. Controller branches can skip either path. Neither timestep,
  helper approximation, surface selection nor mandatory invocation is proved.
* The secondary helper moves ECX to EAX at 88A480. Its floating-point body
  88A482–88A49D uses [ESP+4] and writes [EAX], [EAX+4], [EAX+8].
  The X and Y stores occur at 88A48E and 88A495. The helper ends in RET 4.
  The body has a decoder proof and concrete regression only.

## Principal statements and dependency matrix

Ranges are half-open. All the application declarations below are in
Ax86.CaseStudies.Bully.Velocity. For exact Lean types, see
[Statements07.md](Statements07.md), extracted from the checked declarations.
The actual byte splits and expected packets are in Velocity.lean. Fetch
certificates check every truncated prefix and the final packet. They certify
the behavior of this decoder without claiming full ISA decoder soundness.

| Declaration | Evidence and required input | Established result | Open obligations |
|---|---|---|---|
| impulse_decode, shared_decode | Original fixture lists | 22 instructions/103 bytes at 46A7E9, including reversed pop division, and 11/28 at 88A482. Complete consumption and total length | General execution for the full sequences |
| reciprocal_tick, reciprocal_error | 46A7F1 DE F1, ST(0)=1, ST(1)=positive finite mass, nearest-even, valid precision and extended range strictly above minimum exponent | Actual tick to 46A7F3, pop, GPR and memory preservation, finite top and absolute reciprocal error at most half the quotient grid spacing | Derive input stack from FLD and FLD1, follow binary32 store and all three component products |
| linear_impulse_execution | 46A820–46A840: D9442404 D88624010000 D99E24010000 D98628010000 D8442408 D99E28010000. Normal x,y and pre-scaled j,k at mapped fields, one free push slot, Impulse code/separation guards | Six ticks, output memory decodes to the twice-rounded sums j+x and y+k. TOP and all slots restored. Registers, control and integer flags unchanged. Only ESI+124h through +12Bh may change | Derive j,k from the original vector and mass. Supply runtime pointer validity and separation |
| impulse_squared | Same block and hypotheses | Applies original Bully.Physics.impulse_normSq_delta twice with multiplier 1, first to the already-scaled increment J then to rounding error e. Gives both component bounds, norm bound and exact change 2 dot(v,J)+normSq(J)+2 dot(v+J,e)+normSq(e) | Bounds cover the two additions and their stores. No error estimate relative to raw J/m yet |
| impulse_upper | Same, plus speed(J) ≤ B | Actual stored speed ≤ speed(v)+B+E, squared-speed increase ≤ 2 speed(v)(B+E)+(B+E)^2 | Derive B from mass, contacts and scaled-product rounding |
| velocity_damping_execution | 614FC1–614FD7: D903 D9442410 D9C0 DECA D9C9 D91B D9C0 D84B04 D95B04. Three free slots, normal X,Y and actual multiplier at ESP+10h, Damping guards | Nine ticks. X and Y are scaled and stored at EBX and EBX+4. Only EBX..EBX+7 may change. GPRs, EFLAGS and control preserved. TOP decreases by one, ST(0) retains the multiplier for Z | Prove EBX identity, call result, selection and subsequent Z handling |
| damping_contraction | Same, plus d ≥ 0 | Actual horizontal result z=d v+e, component and Euclidean error bounds, speed(z) ≤ d speed(v)+E and squared version. Strict if E < (1-d)speed(v) | For 0≤d<1 this suffices above E/(1-d). Below it the result is inconclusive. Rounding can retain a component within its rounding interval. No fixed-point classification is proved |
| X87.recurrence, repeated_updates | Per-step inequalities with uniform budgets and 0≤d<1 | Geometric bound and max invariant. Conditional impulse-before-damping order yields additive term d B+E | Actual order, schedule, uniform bounds, no additional writers |
| ZigzagAcceleration.advance_delta, two_updates, steering_update_delta | Contact solver 60CAE0, calls through 60D4AE, front/rear sampling and damping | Upstream inspected, no new import or contact proof | ContactGeometry, saturation, effective mass, sqrt, orientation, angular resampling and runtime parameters |
| Global speed | Flat tarmac, uninterrupted ground contact, no braking, jumping, collisions or external acceleration | No numeric bound claimed | Prove path reachability, mandatory damping, controller multiplicity, continuous writer coverage and inductive invariant |

The frame proofs use modular 32-bit addresses. Separate requires all four bytes
of a later read to avoid the preceding store. Adjacent fields are disjoint even
at wraparound. Code needed after the first store is protected by CodeAt.
Whole-block code preservation follows from the byte frame when both destinations
are disjoint from it. No global non-alias or object ownership assumption is hidden.

## Numerical model and trust

X87.divideQ uses integer binade comparison, a shifted numerator/denominator,
quotient and remainder, sign-aware rounding and carry normalization. Supported
register encodings are D8 /6 and /7, DE /6 and /7 with ModR/M mode 3.
The pop forms reverse the encoding convention. FDIVRP ST(1),ST(0) computes
old ST(0)/old ST(1). Valid PC settings are 24,53,64 with all four RC modes.
The supported finish path updates PE and C1 and marks C0/C2/C3 undefined.
Signed zero numerators are supported with finite nonzero denominator.
Zero divisors, zero/zero, special values, denormals, tiny results, overflow,
reserved precision and unmasked inexact stop explicitly. These are model
limits, not complete hardware exception handling. Memory division forms,
DC destination forms, binary64 stores and sqrt remain open.

X87.divideQ_grid proves a carry-aware cross-multiplied nearest bound.
X87.quotient_error interprets positive-sign operands and bounds the real error
of the compact quotient by 2^(a.exp-b.exp-quotientShift)/2. reciprocal_error
connects that statement to the actual tick. The vector theorems assume
nearest-even, PE masked and no pending exception. X87.Range checks normal
exponent and significand ranges and sufficient input width, excluding zero,
underflow, overflow, specials and narrow cancellation. X87.two_rounds adds
the selected precision half-quantum and the binary32 half-quantum for the actual
intermediate. E is the Euclidean norm of those two component budgets. Degenerate
cases outside the proof domain may still run, including cancellation to zero.

integration/LinearImpulse.lean is the upstream MIT module at the research
revision above, with its broad Mathlib import narrowed to Mathlib.Tactic.
Definitions, theorem statements and proofs are preserved. See LICENSE.physics.
Lean kernel, foundational axioms, compiler for native checks, compiled Mathlib
cache, flat-memory model, opcode semantics and PE extraction remain trust
boundaries. The build log includes #print axioms. Some bit-vector results use
Lean.ofReduceBool. Regression examples using native_decide do not enter the
general proofs. The byte checker does not prove image identity within Lean.

## Reproduction and verification

Use Lean 4.19.0, Python 3, Unicorn 2.1.4, Bash and GCC on x86-64 Linux.

```sh
lake build
python3 -m pip install unicorn==2.1.4
python3 tests/differential.py
python3 tests/x87.py
python3 tests/steering.py
python3 tests/bully_bytes.py /path/to/Bully.exe
python3 tests/bully_bytes.py --velocity /path/to/Bully.exe
bash integration/build.sh
```

Omit the executable paths for fixture-only checks. The existing integration
script supports MATHLIB_DIR pointing to Mathlib v4.19.0. That prebuilt route
was tested. Remote Actions and automatic Git cloning were not run here.
CI now also invokes the fixture checker and integration script.

The original core built successfully. During development a duplicate enum
normalizer declaration in combined imports and a BitVec exponent literal in
new tests broke builds. Both were corrected. The final separate verification
tree passed core (54 jobs), integration (11 jobs), 2697 Unicorn cases,
3504 native x87 cases including 1728 division cases, and 672 steering cases.
All 6 new ranges (245 bytes) and 8 earlier ranges (173 bytes) matched the image.
The complete three-component impulse example and both scale bodies ran in
Lean regression checks. The placeholder scan passed. See verification07.log.

Next, compose the reciprocal store/reload and scaled products into the six-step
theorem. Then verify the secondary scale path symbolically, derive helper and
timestep bounds, and establish the actual update order before using recurrence.
