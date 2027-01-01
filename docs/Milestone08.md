# Update 08 — impulse error, vector scaling and damping

Apply over Ax86 main at `ef8a420092a97ba454e0e60820a218013c836323b2c165fe28221d056c6fd7cb`.
No deletions or README changes. The case study uses the original six velocity
fixtures in tests/fixtures/velocity.json and VelocityBytes.lean. The image
SHA-256 is `457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b`.
It is checked externally and is not distributed. The checker reads PE sections
without executing the game. Address ranges below are half open.

## What the machine theorems establish

The namespace is Ax86.CaseStudies.Bully.Velocity. Lean checks the actual
incremental fetch and tick at each instruction using byte certificates.
The claims concern Ax86 flat-memory execution. The proofs do not independently
validate the entire decoder or Intel semantics.

| Location | Theorem | Machine inputs and verified effects |
|---|---|---|
| 46A7E9–46A7F1 | start | FLD [ESI+158h] and FLD1 put the mass word and one in the required order. Two free stack slots. |
| 46A7F1–46A820 | products_execution | FDIVRP, FSTP [ESP+10h], reload, two duplicates, three FMUL and three FSTP. Reads original words at ESP+C0h/C4h/C8h. The proof separates these from scratch and derives all three final reads at ESP+4/+8/+Ch. |
| 46A7E9–46A820 | all_products | 13 instructions. Each stored increment has an absolute error bound relative to the corresponding original component divided by mass. |
| 46A7E9–46A840 | raw_impulse, contact_machine | 19 instructions including the X and Y stores at 46A82A and 46A83A. The result at ESI+124h/+128h satisfies the bounded update and the contact-frame speed test. No assertion about the subsequent Z addition. |
| 88A480–88A4A1 | shared_execution, shared_refinement | 13 instructions including MOV EAX,ECX and RET 4. The three output words at entry ECX+0/+4/+8 satisfy separate two-round bounds. The multiplier comes from entry ESP+4. EAX holds the pointer, ESP increases by 8, TOP and control are restored. The return address is read from the final stack memory, so applications must exclude clobbering to establish a particular original target. |
| 614F54–614F65 and 614FA4–614FB5 | Power.power_call, Power.widened, Power.exact_base | Load the two binary64 constants at 8FFCF8 and 900D40 respectively, then binary32 [C1A9A4]. CALL puts the fall-through address on the stack and transfers to 85CB70. At entry ST(0) is the timestep and ST(1) the widened base. |
| 614FB5–614FD7 | Power.power_store, Power.returned_damping | 12 instructions from an explicit returned value. Store, reload, second store and inline X/Y scaling with a bound that uses the helper residual. |
| Across 85CB70 | Power.timestep_damping | Conditional composition using Power.Helper. The runtime implementation and an independent residual estimate remain open. |

## Refinement and hypotheses

Let m be the positive loaded mass, J the original impulse, p the precision,
q the p-bit reciprocal and l its binary32 reload. Let B(x,k) be the half-grid
budget in integration/Numerical.lean and A(x,p) the sum of B(x,p) and
B(round_p(x),24). The error bound is local to the actual exponents, without
a relative-error assumption at zero.

* R is the division half-grid from quotient_error plus B(q,24).
* Each stored product deviates from J_i/m by at most
  P_i = |J_i| R + A(l J_i,p).
* For each horizontal component, let S_i be the exact sum of the input velocity
  and the reloaded, rounded product. The total error is at most
  X_i = P_i + A(S_i,p). The speed of the error vector is bounded by
  sqrt(X_x² + X_y²). This includes the mass reciprocal, both narrowing steps
  before addition, x87 arithmetic and final narrowing. It begins at the input
  binary32 words. The error of constructing J in the contact solver is separate.

Entry, Inputs, Finish and InitialXY spell out the guards. The memory witnesses
are constrained by write32 equations, and the output bit witnesses by asSingle
equations. They can be computed without running the instruction sequence.
Finish checks the effective code and the two velocity inputs after scratch
writes. InitialXY also checks the original velocities. Neither requires the
final velocities. The fixtures in Ax86Tests instantiate the symbolic guards at
53-bit precision, including 1/3. For X=1 and Jx=2 this yields 3FD55556,
one binary32 step above rounding 5/3 directly (3FD55555).

All numerical theorems use nearest-even, masked precision exceptions, no pending
exception, supported precision, normal words and explicit exponent and width
guards. Range.wide excludes some small results including strong cancellation.
Zeros, specials, subnormal paths and exceptions are outside these theorems.
No assumption makes binary32 and real arithmetic interchangeable.

The impulse theorem specializes Contact.advance_delta to d=1 because the
instruction range contains no damping. Contact.horizontal_acceleration then
tests the actual increment J/m plus the residual in an arbitrary orthonormal
frame. This proves an equivalence, not that a specific contact accelerates.
No update order, contact geometry, wheel sampling, solver branch or recurrence
is inferred from separate fragments.

For inline damping the ideal D is (15938355/16777216)^dt. If the returned
dyadic d differs from D by at most ε, the effective multiplier differs by at
most E = ε + B(d,24). The second store requires an explicit exact repacking
certificate. With nonnegative multiplier, speed after the two stores is at most
(D+E) speed before + Rxy, where Rxy is the Euclidean product-rounding budget.
Strict contraction follows when Rxy < (1-D-E) speed before. The other base is
4152361/4194304. The secondary argument forwarding after 614F65 is still open.

The runtime entry at 85CB70 checks [020EACC0], MXCSR and the x87 control
word. Inspection of the image shows a jump to 869F10 or a path through 85CBAB
with binary64 stores. These paths are not verified. Power.Helper requires a
successful bounded Ax86 run from the actual call state to the stipulated return
and a residual bound. Current instruction support cannot discharge this for
the full runtime. Use returned_damping independently for post-call reasoning.

## Source, trust and reproduction

The research revision is `1cc870208767657bf75d189273c6c3c7e00cd2ace404eb2b9b0c488756750322`
of nineflowersoflotus/bully-skateboard-physics. The four upstream lean/
files were compared against GitHub. See integration/LICENSE.physics (MIT).
ContactGeometry and ZigzagAcceleration retain the original proofs. ContactImpulse
uses Lean 4.19 spellings for adding inequalities and negating a strict inequality.
PeriodicSteering includes the dependency subset through periodic_orbit and
the angular definition. Line endings are normalized. Mathlib stays isolated.

Use the pinned Lean 4.19.0 and Mathlib v4.19.0, Python 3, Bash and x86-64 GCC.
The existing workflow builds the new default targets. For a prebuilt Mathlib
checkout set MATHLIB_DIR to its absolute path. Omit the image arguments for
fixture-only comparisons.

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

The axiom reports include propext, Classical.choice, Quot.sound and, for
bit-vector decision procedures, Lean.ofReduceBool. Trust includes Lean's
kernel, native evaluation where indicated, Mathlib and the compiled dependency
cache. The input image mapping and the interpretation of game fields remain
external. Next steps are the runtime helper, secondary argument forwarding,
and the contact solver's actual outputs and update schedule.

Local validation passed on a clean core tree and a rebuilt integration package
using precompiled Mathlib. See verification08.log. The suite passed 2,697
Unicorn, 3,504 native x87 and 672 steering differential cases. The PE checker
confirmed both fixture sets, 14 ranges totalling 418 bytes. The placeholder
scan passed. GitHub Actions and the cold Mathlib download were not run.
