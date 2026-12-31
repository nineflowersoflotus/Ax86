# Ax86
Lean 4 framework for compositional verification and mathematical refinement of x86 binaries.

Build with `lake build`. Initial restricted IA-32 model: register MOV, NOP, partial byte memory, sequential execution and Hoare composition. Decoder supports unprefixed B8–BF and 90. Faults, fetching, segmentation, prefixes and asynchronous events are excluded. Compilation pending.
