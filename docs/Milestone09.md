# Ax86 09 — From binary bytes to checked function contracts

Base revision of nineflowersoflotus/Ax86 on main

`891ba111a6d2aa9321da3af87cbe68eac79c67c8a85d7ff44ed2327cb4860db3`

Extract the patch at the repository root. No deletions, toolchain changes, README edits or new core dependencies are needed. The base workflow was successful when inspected. The changed workflow has been tested locally through its build and test commands. A hosted run for these changes is still pending publication.

## Result

The shortest end-to-end example is the GCC function `save_if_nonzero`. The CLI reads the binary, asks the Lean decoder for candidates, constructs four checked sites, unfolds the control flow in Lean and specializes a supplied proof of the generated conditions. The resulting `Ax86.Generated.trace` gives a witnessed list of checked fetches, an evaluated symbolic summary, actual successful `runFuel` execution and the functional postcondition on the same final state. A changed JE to JNE fails verification against the original proof. The caller supplies Lean source for the specification and its functional proof.

See [the printed statements](09/statements.txt) for the exact quantified results and expanded contracts, [a generated proof](09/FinalSave.lean) for the complete example, and [the ledger](09/ledger.json) for dependencies. Eleven scoped targets have Lean proofs, including one inherited numerical target, five are tested implementation targets and two are pending. These counts describe specific ledger entries, not percentages of IA-32 coverage.

## Audit and changes

| Area | Baseline and change | Limit of the result |
| --- | --- | --- |
| ISA and machine | Existing 32-bit bit-vectors, overlapping byte registers, word updates, six optional flags, flat byte memory, EIP and x87. Trace classification now exposes unsupported floating-point states separately from faults, unsupported opcodes and unresolved conditions. | External exhaustive matches on Exit must handle unsupportedFP. No general prefix, segmentation, page, interrupt or operating-system model. |
| Decoding | Existing incrementally checked fetch and independent encoding fragment. Added independent rules for 85 D2 and 89 11 with arbitrary trailing bytes. Conditional.encoding includes the short JE and RET. | [58 coverage rows](09/coverage.csv) group forms and test evidence. Related results can concern one encoding only. A fetch certificate checks the Ax86 decoder and all shorter prefixes. It does not establish Intel equivalence for every opcode. |
| Symbolic execution | The earlier read-oriented terms omitted the FPU from their state relation. The new VC.Expr language includes full-state substitution, arbitrary BitVec widths, booleans, memory, conditional expressions, flags, effective addresses and x87 stack projections. | Operators can be Lean functions. Only selected memory, branch and return effects are decomposed. Other packets use the existing dispatch semantics. Constant branch selection is simplified. No exported SMT language or automatic DAG sharing. |
| Memory | Writes require mapped bytes. Expr.forward and overlap cover full and partial forwarding including modular wraparound. Frame.store, join, read and code isolate writes. CheckedWrite specializes to the existing flat operation. | Permissions are optional proof predicates. The interpreter does not enforce OS access permissions. Disjointness or an explicit overlapping result is needed. |
| Program logic | Retained fixed-step contracts, existing fuel composition lemmas and older x87 separation proofs for compatibility. Added a shared finite-plan logic, branch and call rules, termination by natural rank and a general region frame. | Existing parallel formulations remain. Only explicit contracts and invariants close call and loop obligations. |
| Floating point | Retained the finite x87 model, precise rounding code, unsupported cases, native tests and conditional Mathlib bounds on impulse and damping. | No extension to SSE, nonfinite arithmetic, runtime power internals or new numerical error bounds. |
| Analysis | New raw, PE32 and i386 little-endian ELF32 ET_EXEC reader, instruction and graph reports, certificate generation and Lean replay. | File-backed executable bytes only. No relocation processing, imports, zero filling, dynamic linking or loader correctness proof. |

### What is proved

* `lift_sound` equates evaluating a lifted packet to dispatch, including errors. `symbolic_step` uses full-state denotation, substitution and a successful concrete fetch to relate it to one tick. Failures cannot be discarded by a later write.
* `generate` checks the current PC and byte image at each visit, so even writes before future fetches require a proof. Every flag completion at each instruction must retire successfully and establish the selected continuation. This includes the partial interpreter with no completion. A branch on genuinely unknown flags can therefore fail even if two completed paths would both be safe.
* `sound` proves Total, finite successful execution to a state satisfying Q. The boundary is the supplied postcondition, not a hardware halt. `coverage` constructs a checked path for each schedule, recording presence, fetch, transition and successor. `certified_run` identifies the summary result with fuel execution for the ordinary interpreter. These are reachable-path claims conditional on the VCs. A list of proposed sites alone carries no such guarantee.
* `compose` is an equivalence between the obligations for appended plans and nested obligations. `Total.bind` composes total contracts. `loop` uses an invariant and a strict natural-number decrease. Calls require a successful stack write and a proof for the callee and continuation. Missing nodes, unresolved calls and exhausted unfolding yield blocked plans and false obligations.
* `ax86_decode`, `ax86_step` and `ax86_separate` automate prefix checking, local execution reasoning and modular separation. No external solver result is accepted. See `Ax86/Verification` for Expressions, Footprint, Flow, Rules and Certificate.

### Machine-level examples

The three independent inputs are freestanding i386 fastcall functions. [Fixture metadata](09/fixtures.json) records the compiler flags, SHA-256, mappings, entry addresses and complete text bytes. The raw text base is 0x1000, with the pair's outer entry at 0x1004. The tests compile the C sources, link with `ld -m elf_i386 -Ttext 0x1000 -e ENTRY`, extract `.text` via objcopy and compare it to the committed bytes. [FixtureCheck](09/FixtureCheck.lean) checks the three literals against Lean definitions. The claims concern machine code under explicit contracts. Compiler correctness is unnecessary.

| Contract | Assumptions beyond entry and code | Established effects |
| --- | --- | --- |
| Conditional.binary_correct | Return address at ESP. Only for nonzero EDX, a mapped word at ECX away from the return slot and the final RET byte. | Zero leaves all memory unchanged, even for an unmapped destination. Otherwise stores EDX and frames all other bytes. Preserves the return word, FPU and GPRs except ESP, which advances by four. Returns to the given address. |
| Fill.fill_correct and binary_correct | EDX count below 2^30. Each four-byte cell at ECX + 4i is mapped and separated from code and the saved target. | All original indices receive i, with all other memory framed. EDX becomes zero, ESP advances by four and the remaining registers and FPU are preserved. Pairwise disjointness follows from the size bound. The loop terminates by decreasing EDX.toNat without a fixed unroll limit. This loop writes the array and reads the return slot. A loop reading prior array values remains open. |
| CallPair.plus_two | Mapped return address and mapped scratch word at ESP − 4 separate from code. | Direct CALL enters the independently specified LEA/RET callee. INC and RET complete EAX = ECX + 2 modulo 2^32. Preserves EBX, EBP, ESI, EDI and FPU, advances original ESP by four and confines changes to the scratch word. The contract uses the common cdeclGPR preservation predicate with a fastcall input. |

### Bully regression

The checked PE32 SHA-256 is `457b595ae70e92031b04954de36525e52dd9ab5eb5f7364480ad2542e8a7d67b`. The executable is excluded. Both fixture manifests matched the image across 14 ranges totaling 418 bytes. The 17-byte fragment at 0x6138EB and 0x61394E is `f6 c4 41 89 6c 24 10 74 08 c7 44 24 10 01 00 00 00`. SignFlow.sign_correct uses one parameterized proof for both locations and both branches. It requires the image, a mapped word at ESP + 16 and separation from the ten bytes after the first store. If AH masked by 0x41 is zero the word receives EBP, otherwise it receives one. Execution reaches entry + 17 with all GPRs, FPU and other memory preserved. AH and EBP are incoming values. Deriving their meaning from earlier comparisons is a separate obligation.

The shared scaling helper at 0x88A480 was also loaded directly from the PE. [The analysis](09/pe.json) and [generated certificate](09/FinalShared.lean) cover 13 sites in 33 bytes. This run certifies instruction fetch. The previous numerical results retain their original hypotheses.

## Reproduction

Use Linux x86-64 with native x87, the repository's Lean 4.19.0, Python 3.10 or later, pip in a virtual environment, GCC with i386 code generation and GNU binutils. Tested with Debian GCC 14.2.0. Different code generation triggers a deliberate byte mismatch. Commands run from the root.

```bash
python3 -m pip install unicorn==2.1.4
lake build
python3 tests/differential.py
python3 tests/x87.py
python3 tests/steering.py
python3 tests/engine.py
python3 tests/bully_bytes.py
python3 tests/bully_bytes.py --velocity
bash integration/build.sh
lake env lean tools/Audit.lean > /tmp/ax86-statements.txt
diff -u docs/09/statements.txt /tmp/ax86-statements.txt
lake env lean docs/09/FixtureCheck.lean
lake env lean docs/09/FinalSave.lean
lake env lean docs/09/FinalShared.lean
python3 -B tools/bench.py
```

The integration script accepts MATHLIB_DIR pointing at Mathlib v4.19.0 or fetches its dependencies. Local validation used prebuilt Mathlib dependencies and rebuilt the isolated bridge. A cold network install was not tested. The two generated artifacts are standalone files with a common namespace. Check each separately.

```bash
tmp=$(mktemp -d)
f=tests/conditional/save.bin
python3 tools/ax86.py inspect "$f"
python3 tools/ax86.py decode "$f" --address 0x1000
python3 tools/ax86.py cfg "$f" --function 0x1000
python3 tools/ax86.py verify "$f" --spec tests/conditional/Spec.lean.in --output "$tmp/Save.lean"
python3 tools/ax86.py check "$tmp/Save.lean"
```

To repeat the optional image checks, set BULLY_EXE to the path of the matching local executable.

```bash
python3 tests/bully_bytes.py "$BULLY_EXE"
python3 tests/bully_bytes.py --velocity "$BULLY_EXE"
python3 tools/ax86.py certify "$BULLY_EXE" --function 0x88a480 --output "$tmp/Shared.lean"
```

The raw base defaults to 0x1000. Use --format raw and --base when needed. JSON goes to stdout, diagnostics to stderr. The discovery limit defaults to 256 instructions. Fuel defaults to the number of discovered sites. Use fresh output paths. A call requiring a contract, truncated packet, missing executable mapping or exceeded limit prevents certification. Cycles can have valid individual sites even when the finite plan blocks. The standalone Fill proof uses a manual cutpoint.

## Validation, trust and performance

[Baseline log](09/baseline.log) and [clean validation log](09/validation.log) record both builds. Lake built both default targets. All 2,697 integer Unicorn, 3,504 native x87, 672 steering and 173 additional whole-function Unicorn comparisons passed. The last suite checks final PC, retired count, GPRs, scratch and data words. It also checks malformed inputs, incomplete discovery, mutation rejection, compiler output and ELF proof replay. CI now runs that suite and extends the existing placeholder scan. The Mathlib integration passed. No proof placeholders or new axiom declarations were found.

Lean's kernel checks the generated evidence against Ax86. The main generated trace and binary results depend on propext, Classical.choice and Quot.sound. The symbolic step and certified_run use propext and Quot.sound. CallPair.plus_two additionally depends on Lean.ofReduceBool through bit-vector automation, which requires trust in native evaluation. Existing integration results may also use native evaluation. Review the printed dependencies in the logs. Treat specifications and Lean imports as trusted source code. The CLI runs Lean without sandboxing and cannot certify the intent or consistency of arbitrary user-supplied specifications. Parsing, section selection, hashing and binding file bytes to initial memory remain external. Recheck the manifests and BytesAt assumptions. No differential oracle is a proof premise.

[Benchmarks](09/bench.json) include process startup with built dependencies. For save, generation took 0.2382 s, checking took 0.4539 s and the checker peaked at 445,856 KiB. Four of four site certificates were automatic. One top-level functional VC used a human-written proof reused without editing for raw and ELF input. The emitted source is 1,625 bytes excluding imports' contents. The known examples have fixed path counts. The NOP sequences plus RET measure automatic site evidence only. Checking 129 sites took 1.8885 s. No general path-scaling or percentage reduction in manual proof effort is inferred.

## Next steps

1. Add loop cutpoint and callee-contract annotations to the generator. Use the existing Fill and CallPair proofs to test them, then add a read-modify-write array loop.
2. Extend independent ModR/M and SIB encoding relations. Bind checked file offsets to initial memory and formalize permission enforcement.
3. Add inspectable expression sharing and a proof-reconstructing solver interface with separate alias, invariant and timeout diagnostics. Reduce native evaluation dependencies.
4. Carry the steering comparison through the status word into SignFlow and apply the plan logic to the scaling and power helpers. Retain explicit rounding and approximation bounds.
