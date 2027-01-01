# Update 06 — machine arithmetic and the steering model

This is a cumulative patch against Ax86 main at
`448631dca5e04e125bdd2ea6f7cbe3559c5e904d9a68fa9fe8eb063379a8fe96`.
Main still contained Update 04. Update 05 was applied and built first. The ZIP
can also be extracted over those Update 05 files. No deletions or README edits.

## Reproduce on x86-64 Linux

Use the pinned Lean 4.19.0 toolchain, git, GCC, Python 3 and Bash. From the root:

```sh
lake build
python3 -m pip install unicorn==2.1.4
python3 tests/differential.py
python3 tests/x87.py
python3 tests/bully_bytes.py /path/to/Bully.exe
python3 tests/steering.py
bash integration/build.sh
```

The binary argument can be omitted for fixture-only checking. The image is not
distributed. The script builds the core, obtains Mathlib v4.19.0 and its cache,
links its prebuilt namespaces and the core into a clean private build directory,
and runs the separate package's `lake build`. With an existing matching checkout,
use `MATHLIB_DIR=/absolute/path/to/mathlib4 bash integration/build.sh`.
Always rerun the script after external dependency changes because the link-based
package does not track those changes. The core remains Std-only. The tested
environment used the MATHLIB_DIR route with the release source archive and
manifest-pinned dependencies. Git HTTPS failed certificate validation here.
Source archives were retrieved with TLS certificate checks disabled and the
Mathlib cache utility was run directly without the optional widget release
download. No changes to Mathlib mathematical source were required. The
automatic git clone route has not been exercised in this environment.

## Provenance and original theorem

The executable SHA-256 is
`457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b`.
The existing fixture checks all 8 ranges against that PE32 image. See
[BullySteeringVerification.md](BullySteeringVerification.md) for the enclosing
listings, original finite proofs and complete field/address matrix, and
[BullySteeringGeneralVerification.md](BullySteeringGeneralVerification.md) for
the tail preconditions. Their status statements describe earlier milestones.

The integration package includes the actual MIT-licensed
[SteeringAmplification.lean](https://github.com/nineflowersoflotus/bully-skateboard-physics/blob/3acaba7f4af6422ae09cf85918a9cd1f49fac4f3b0bfbeb8bf2a4e6d6836aecb/lean/SteeringAmplification.lean).
Original SHA-256 is `dbfdfb5e0a8af2e710b305a746e3f36800c711330f5dcb474a86bf932eb6c263`.
Six proof lines were adapted for Mathlib 4.19.0, replacing unavailable
not_gt and ite lemmas, correcting add_lt_add_left naming and making absolute
value normalization explicit. Definitions, theorem statements and namespace
are preserved. See integration/LICENSE.physics. This dependency is imported by
Bridge and Amplification. Other physics modules remain outside the build.

## Statement and assumptions of each result

All addresses below are hexadecimal virtual addresses. Endpoints are exclusive.
The Lean declarations in the listed modules give the complete quantified types.

| Declaration | Instructions and preconditions | Conclusion and boundary |
|---|---|---|
| Coefficient.lean, parity_selection | 6138E9–6138EB, 7A 63, known PF and those bytes | One actual tick preserves the rest of the state, with EIP 61394E for PF set and 6138EB otherwise. The preceding comparisons still need a symbolic proof. |
| Coefficient.multiply | 61392C DC 0D 50 0D 90 00 or 61398F DC 0D F8 16 93 00. Entry code and matching literal at 900D50 or 9316F8, finite ST(0), ready FPU, valid PC and ExtendedRange | One tick advances EIP by six and updates only the modeled FPU and EIP. ST(0) is the packed product at the selected PC/RC. The code certificate takes the slice directly from the verified fixture. |
| Coefficient.observed_mul and constants | Same instructions, nearest-even and sufficient mantissa width | Real error from the exact product is at most one half quantum. The widened constants are exactly 5033165/8388608 and 13/2 from 3FE3333340000000 and 401A000000000000. |
| Coefficient.effective_gain | Two such ticks, opposite input operands r and -r with r=y(1-abs(f)), y>0, abs(f)<1, exponent p>0, sum of the two budgets below (13/2-5033165/8388608)r | Observed signed products a,b satisfy abs(a)<abs(b). Dividing their magnitudes by r gives ordered effective gains. The imported backward_steering_amplification gives strict command magnitude ordering for those gains and arbitrary lateral x. This is a conditional real-model consequence of the observed products. The actual FPU inputs being opposite and exact is an environmental hypothesis. The subsequent executable stores, power and clipping are outside this result. |
| Normal.lean, normal_load, extended_normal, single_normal | Normal binary32 input, or explicit before/after exponent limits and normalized scaled significand bounds | Construct successful widening and finite decoding, extended packing and finite decoding, or binary32 packing and bit interpretation. These are reusable format lemmas. |
| SteeringDomain.lean, TailData.execution | 6139AF–6139BE, D8 4C 24 24 83 C4 10 D8 44 24 6C D9 5C 24 6C. Entry and Domain | Four ticks, CommonPostcondition and exact decoded output. fromWords constructs the input decoding witnesses from two normal exponent checks and an integer multiplier of plus or minus one. No intermediate or output pack-success witness is required. |
| SteeringJoin.lean, load_join and joined_execution | 613948 DB 44 24 20 then 61394C EB 61, or 6139AB DB 44 24 20 falling through to the common tail. BeforeLoad includes mapped signed integer at ESP+20h, matching multiplier, free push slot, code, data, controls and output separation | Actual forward six-step or backward five-step execution ends at 6139BE. ESP advances 16, other GPRs and control survive, TOP is restored, ST(0..6) survive, ST(7) ends empty. The only write footprint is entry ESP+7Ch through +7Fh. The sign word is loaded, its earlier assignment remains an obligation. |
| Numerical.lean, real_mul, real_add, quantized_real | Dyadics interpreted as signed mantissas times two to their integer exponent. Quantization needs nonzero input and width at least p>0 | Exact pre-round multiplication and aligned addition including cancellation. The nearest-even quantizer including carry has error at most budget(d,p)=quantum(d,p) times 2^d.exp / 2. |
| Bridge.machine_bound and Amplification.joined_bound in the TailData namespace | Four-instruction or joined suffix above, with valid PC (24,53,64), nearest-even, finite operands, masked PE, no pending exception and Domain | Observed final memory word w satisfies abs(w-(s*a+x)) ≤ budget(mul,p)+budget(add,p)+budget(sum,24). Here s,a,x are the actual decoded multiplier, adjustment and lateral operands. Each successive budget uses the actual previous rounded value. |
| TailData.paired_projection | Two machine_bound runs whose ideal magnitude gap exceeds their two total budgets | Stored magnitudes are strictly ordered. The imported clip_magnitude proves that mathematical clipping preserves strictness iff the smaller stored magnitude is below one. This projects clip directly on the two stores and does not claim execution of the subsequent game code. |

The model uses flat mapped memory, modular addressing, supported x87 status
and no asynchronous interference. Range checks exclude exceptional, tiny and
overflowing results. The real addition lemma handles cancellation, but the
three-term execution theorem excludes zero or too-narrow product/sum
mantissas. Exact sign cancellation, y=0, abs(f)=1 and gaps smaller than the
budgets require separate reasoning. A failed margin check is inconclusive.
No uniform optimal domain is claimed. No new binary64 store, division,
square root or exception-delivery semantics are included.

## Remaining dependency graph for the restricted speed question

Scope is ordinary free-roam flat tarmac, continuous ground contact, no braking,
jumps, obstacle collisions or external acceleration. These are intended future
environment constraints, not established reachability facts.

| Dependency | Existing mathematics and evidence | Next formal obligation |
|---|---|---|
| Controller and steering | SteeringAmplification, 6138D5 through 6139BE | Prove symbolic compare/status/TEST, sign assignment and axis/dot call contracts. Derive r with errors from FLD/FSUBRP/FMULP. Connect each proved FMUL to FSTP/FLD/FABS/reloads and the joined suffix. |
| Signed power and smoothing | bully_raw, clipped_iff, 6139EB call 85CB70 through 613AF5 | Verify power approximation, sign restoration, rounded smoothing and clip path before asserting executable command ordering. |
| Periodic motion | PeriodicSteering invariant, attracts, phase_peak, 613A63–613B16 | Derive the rounded recurrence, positive weights, per-frame stability and loop invariant. |
| Contact geometry | ContactGeometry, 6146DC / 614A3F / 614BDE | Verify normal provenance, vector transforms, cross/dot, trig and normalization errors. |
| Effective mass and saturation | ContactImpulse effective_bound, saturation_bound, 60CAE0–60D4AE | Prove reciprocal, sqrt, comparison and cap branches, nonzero denominators and nonnegative scales. |
| Linear update | LinearImpulse impulse_acceleration_sq, 46A7E9–46A83A | Verify division and rounded products/sums at body+124h and +128h, disjointness, and squared-norm error. No new symbolic impulse result. |
| Damping and ordering | ZigzagAcceleration two_updates, 614FCD/614FD4, 88A48E/88A495 | Establish mandatory path and actual coefficients, front/rear sampling order and intervening state changes. |
| Multiplicity and writer closure | Controller scheduler and all reachable body velocity writers | Recover call graph, loop counts and aliases. Compose per-frame contracts including drag and resets. |
| Global invariant | All prior rows | Establish an inductive bound only after numerical stability and coverage close. No numerical speed bound follows here. |

## Trust and audit

The Lean toolchain, compiled dependencies, architecture model, source
provenance and PE checker are trusted. Proofs concern Ax86 execution under the
stated assumptions. Native comparisons test the implementation independently.
The embedded #print axioms checks report propext, Classical.choice and
Quot.sound for effective_gain. The joined and tail output results additionally
use Lean.ofReduceBool via the binary32 bit-vector proof. Native regression
checks are not inputs to the physics proofs. No new postulates were declared.

## Executed results

The fresh source tree built successfully on Lean 4.19.0 (47 core jobs,
6 integration jobs). Ax86Tests includes an admissible TailData.Domain
example, a negative normal load, a rejected subnormal and an undefined-PF
branch. All 2,697 Unicorn, 1,776 native x87 and 672 steering differential
cases passed. The last suite adds 96 near-threshold cases across PC and RC.
All 173 fixture bytes matched the supplied image. The placeholder scan
passed across core, tests and integration. See verification06.log for the
actual run. Remote CI was not run. Existing core CI runs the expanded test
suite but requires a separate invocation for Mathlib.
