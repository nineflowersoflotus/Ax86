import Ax86.Binary.Program
namespace Ax86

/-- A certificate for an independent sequence of encoding rules. It includes
    the byte partition and an abstract packet for each instruction. -/
inductive EncodedSequence : List Word8 → List Packet → Prop where
  | nil : EncodedSequence [] []
  | integer {bs rest p ps} : Encoding bs p → EncodedSequence rest ps →
      EncodedSequence (bs ++ rest) (p :: ps)
  | floating {bs rest p ps} : FPEncoding bs p → EncodedSequence rest ps →
      EncodedSequence (bs ++ rest) (p :: ps)

/-- Decode a fixed number of consecutive packets (not a control-flow trace). -/
def decodeSequence : Nat → List Word8 → Except DecodeError (List Packet × List Word8)
  | 0, bs => .ok ([],bs)
  | n+1, bs => do
    let (p, rest) ← decodePacket bs
    let (ps, tail) ← decodeSequence n rest
    return (p::ps,tail)

theorem EncodedSequence.lengths {bs ps} (h : EncodedSequence bs ps) :
    bs.length = (ps.map Packet.length).sum := by
  induction h with
  | nil => rfl
  | integer he _ ih => simp [List.length_append, ← he.length_eq, ih]
  | floating he _ ih => simp [List.length_append, ← he.length_eq, ih]

theorem EncodedSequence.correct {bs ps} (h : EncodedSequence bs ps) (tail : List Word8) :
    decodeSequence ps.length (bs ++ tail) = .ok (ps,tail) := by
  induction h with
  | nil => rfl
  | integer he _ ih =>
    simp only [List.length_cons, decodeSequence, List.append_assoc, he.decode]
    simp [Bind.bind, Except.bind, ih, Pure.pure, Except.pure]
  | floating he _ ih =>
    simp only [List.length_cons, decodeSequence, List.append_assoc, he.decode]
    simp [Bind.bind, Except.bind, ih, Pure.pure, Except.pure]
end Ax86
