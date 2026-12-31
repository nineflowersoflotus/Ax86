# Ax86
Lean 4 framework for compositional verification and mathematical refinement of x86 binaries.

Build with `lake build`. Initial restricted IA-32 model: register MOV, NOP, ADD/SUB/CMP immediate and arithmetic flags, partial byte memory, sequential execution and Hoare composition. Decoder supports unprefixed B8–BF, 90, 05, 2D and 3D. Faults, fetching, segmentation, prefixes and asynchronous events are excluded. Compilation pending.

Memory extension: partial mapped little-endian 32-bit reads/writes, effective addresses, register PUSH/POP and MOV load/store semantics with explicit faults. Memory execution is currently separate from sequential execution; ModR/M register MOV decoding is a separate helper. Segmentation, permissions, alignment checks and instruction fetch remain outside the model.

Unified fault-aware execution is available via `step` and `runChecked`; `decodeOperation` additionally supports register PUSH/POP. The legacy register-only runner remains available. CI is configured; successful compilation has yet to be confirmed.
