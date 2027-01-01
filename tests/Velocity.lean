import Ax86.CaseStudies.Bully.VelocityBytes
open Ax86.CaseStudies.Bully.Velocity
def main : IO Unit := do
  for (name,bs) in [("impulse",impulse),("inlineScale",inlineScale),("scaleCall",scaleCall),("shared",shared),("baseInline",baseInline),("baseShared",baseShared)] do
    IO.println s!"{name} {String.intercalate " " (bs.map (fun b => toString b.toNat))}"
