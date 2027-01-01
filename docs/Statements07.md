# Principal Lean declarations

## Ax86/CaseStudies/Bully/VelocityBytes.lean

```lean
theorem impulse_decode : ∃ ps, decodeSequence 22 impulse = .ok (ps,[]) ∧
    ps[2]? = some ⟨.fp (.divReg 1 true true),2⟩ ∧
    (ps.map Packet.length).sum = 103
```

```lean
theorem shared_decode : ∃ ps, decodeSequence 11 ((shared.drop 2).take 28) = .ok (ps,[]) ∧
    (ps.map Packet.length).sum = 28
```

## Ax86/CaseStudies/Bully/Velocity.lean

```lean
theorem i0cert : FetchCertificate [] i0 ⟨.fp (.load dx),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def i1 : List Word8 := [0xd8,0x86,0x24,0x1,0x0,0x0]
theorem i1cert : FetchCertificate [] i1 ⟨.fp (.mem .add vx),6⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
def i2 : List Word8 := [0xd9,0x9e,0x24,0x1,0x0,0x0]
theorem i2cert : FetchCertificate [] i2 ⟨.fp (.store vx true),6⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
def i3 : List Word8 := [0xd9,0x86,0x28,0x1,0x0,0x0]
theorem i3cert : FetchCertificate [] i3 ⟨.fp (.load vy),6⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
def i4 : List Word8 := [0xd8,0x44,0x24,0x8]
theorem i4cert : FetchCertificate [] i4 ⟨.fp (.mem .add dy),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def i5 : List Word8 := [0xd9,0x9e,0x28,0x1,0x0,0x0]
theorem i5cert : FetchCertificate [] i5 ⟨.fp (.store vy true),6⟩ :=
  .more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.last rfl)))))
theorem impulseSlice : (impulse.drop 55).take 32 = i0 ++ i1 ++ i2 ++ i3 ++ i4 ++ i5 := rfl
def d0 : List Word8 := [0xd9,0x3]
theorem d0cert : FetchCertificate [] d0 ⟨.fp (.load bx),2⟩ :=
  .more rfl (.last rfl)
def d1 : List Word8 := [0xd9,0x44,0x24,0x10]
theorem d1cert : FetchCertificate [] d1 ⟨.fp (.load scale),4⟩ :=
  .more rfl (.more rfl (.more rfl (.last rfl)))
def d2 : List Word8 := [0xd9,0xc0]
theorem d2cert : FetchCertificate [] d2 ⟨.fp (.dup 0),2⟩ :=
  .more rfl (.last rfl)
def d3 : List Word8 := [0xde,0xca]
theorem d3cert : FetchCertificate [] d3 ⟨.fp (.reg .mul 2 true),2⟩ :=
  .more rfl (.last rfl)
def d4 : List Word8 := [0xd9,0xc9]
theorem d4cert : FetchCertificate [] d4 ⟨.fp (.exchange 1),2⟩ :=
  .more rfl (.last rfl)
def d5 : List Word8 := [0xd9,0x1b]
theorem d5cert : FetchCertificate [] d5 ⟨.fp (.store bx true),2⟩ :=
  .more rfl (.last rfl)
def d6 : List Word8 := [0xd9,0xc0]
theorem d6cert : FetchCertificate [] d6 ⟨.fp (.dup 0),2⟩ :=
  .more rfl (.last rfl)
def d7 : List Word8 := [0xd8,0x4b,0x4]
theorem d7cert : FetchCertificate [] d7 ⟨.fp (.mem .mul byField),3⟩ :=
  .more rfl (.more rfl (.last rfl))
def d8 : List Word8 := [0xd9,0x5b,0x4]
theorem d8cert : FetchCertificate [] d8 ⟨.fp (.store byField true),3⟩ :=
  .more rfl (.more rfl (.last rfl))
theorem inlineScaleSlice : (inlineScale.drop 29).take 22 = d0 ++ d1 ++ d2 ++ d3 ++ d4 ++ d5 ++ d6 ++ d7 ++ d8 := rfl

structure CodeAt (m : Memory) (pc : Address) (bs : List Word8) (a : Address) : Prop where
  bytes : BytesAt m pc bs
  sep : ∀ i, i < bs.length → Memory.Away32 a (pc + BitVec.ofNat 32 i)

theorem CodeAt.afterWrite {m n pc bs a w} (h : CodeAt m pc bs a)
    (hw : m.write32 a w = some n) : BytesAt n pc bs :=
  Memory.hasBytes_frame hw h.bytes h.sep

structure PairPost (s t : State) (a b last : Address) (x y : Dyadic) : Prop where
  ip : t.eip = last
  regs : t.regs = s.regs
  flags : t.flags = s.flags
  cw : t.fpu.control = s.fpu.control
  output : ∃ u v, t.memory.read32 a = some u ∧ t.memory.read32 b = some v ∧
    binary32 u = .finite x ∧ binary32 v = .finite y
  frame : ∀ j, Memory.Away32 a j → Memory.Away32 b j → t.memory j = s.memory j

theorem pairWrites {s t : State} {m : Memory} {a b last u v x y}
    (ip : t.eip = last) (regs : t.regs = s.regs) (flags : t.flags = s.flags)
    (cw : t.fpu.control = s.fpu.control)
    (hu : s.memory.write32 a u = some m) (hv : m.write32 b v = some t.memory)
    (hx : binary32 u = .finite x) (hy : binary32 v = .finite y)
    (sep : Separate b a) : PairPost s t a b last x y
```

```lean
theorem adjacent (s : State) : Separate (vx.eval s) (vy.eval s) ∧ Separate (vy.eval s) (vx.eval s)
```

```lean
theorem linear_impulse_execution {s x y j k p} (h : Impulse s x y j k p) :
    ∃ t, runFuel 6 s = .ok t ∧ PairPost s t (vx.eval s) (vy.eval s) 0x46a840
      (resultD (opD .add j x) p) (resultD (opD .add y k) p) ∧
      t.fpu.status.top = s.fpu.status.top ∧ t.fpu.slots = s.fpu.slots
```

## Ax86/CaseStudies/Bully/Damping.lean

```lean
theorem adjacentB (s : State) : Separate (bx.eval s) (byField.eval s) ∧
    Separate (byField.eval s) (bx.eval s)
```

```lean
theorem advance {s r t : State} {n : Nat} (h : tick s = .ok r) (hr : runFuel n r = .ok t) :
    runFuel (n+1) s = .ok t
```

```lean
theorem velocity_damping_execution {s x y l p} (h : Damping s x y l p) :
    ∃ t, runFuel 9 s = .ok t ∧ PairPost s t (bx.eval s) (byField.eval s) 0x614fd7
      (resultD (opD .mul x l) p) (resultD (opD .mul l y) p) ∧
      t.fpu.status.top = s.fpu.status.top-1 ∧ t.fpu.st 0 = some (loaded32 l)
```

## Ax86/CaseStudies/Bully/Reciprocal.lean

```lean
theorem reciprocal_bytes : (impulse.drop 8).take 2 = [0xde,0xf1] := rfl
theorem reciprocal_tick {s : State} {u v : Extended} {b : Dyadic} {p : Nat}
    (ip : s.eip = 0x46a7f1) (code : BytesAt s.memory 0x46a7f1 [0xde,0xf1])
    (cfg : Config s.fpu p) (one : s.fpu.st 0 = some u) (mass : s.fpu.st 1 = some v)
    (hu : finite u = .ok numerator) (hv : finite v = .ok b)
    (pos : b.neg = false) (nz : b.mant ≠ 0)
    (bounds : ExtendedRange numerator (divideQ numerator b p .nearestEven) p)
    (lo : -16382 < (divideQ numerator b p .nearestEven).unbiased) :
    let q := divideQ numerator b p .nearestEven
    ∃ t z, tick s = .ok t ∧ t.eip = 0x46a7f3 ∧ t.memory = s.memory ∧ t.regs = s.regs ∧
      t.fpu.status.top = s.fpu.status.top+1 ∧ t.fpu.st 0 = some z ∧
      finite z = .ok (expanded numerator q p)
```

## Ax86/Verification/X87/Division.lean

```lean
theorem divideQ_grid (a b : Dyadic) (p : Nat) (hp : 0 < p) (hb : b.mant ≠ 0) :
    let sh := quotientShift a b p
    let n := a.mant * 2^sh.toNat
    let d := b.mant * 2^(-sh).toNat
    let q := divideQ a b p .nearestEven
    ∃ c : Nat, q.unbiased = a.exp-b.exp+binade a b+c ∧
      2 * (((q.significand * 2^c : Nat) : Int) * d - n).natAbs ≤ d
```

```lean
theorem divReg_transfer {s : State} {i rev pop f}
    (r : Ready s.fpu) (h : divide s.fpu i rev pop = .ok f) :
    executeFP s (.divReg i rev pop) = .ok {s with fpu := f}
```

## integration/Division.lean

```lean
theorem quotient_error (a b : Dyadic) (p : ℕ) (hp : 0 < p) (hb : b.mant ≠ 0)
    (sa : a.neg = false) (sb : b.neg = false) :
    |realD (compact a (divideQ a b p .nearestEven) p) - realD a / realD b| ≤
      unitAt (a.exp-b.exp-quotientShift a b p)/2
```

```lean
theorem reciprocal_error {s : State} {u v : Extended} {b : Dyadic} {p : Nat}
    (ip : s.eip = 0x46a7f1) (code : BytesAt s.memory 0x46a7f1 [0xde,0xf1])
    (cfg : Config s.fpu p) (one : s.fpu.st 0 = some u) (mass : s.fpu.st 1 = some v)
    (hu : finite u = .ok numerator) (hv : finite v = .ok b)
    (pos : b.neg = false) (nz : b.mant ≠ 0)
    (bounds : ExtendedRange numerator (divideQ numerator b p .nearestEven) p)
    (lo : -16382 < (divideQ numerator b p .nearestEven).unbiased) :
    ∃ t z d, tick s = .ok t ∧ t.fpu.st 0 = some z ∧ finite z = .ok d ∧
      |realD d - 1 / realD b| ≤ unitAt (numerator.exp-b.exp-quotientShift numerator b p)/2
```

## integration/Velocity.lean

```lean
theorem two_rounds {x p} (h : Range x p) (hp : 24 ≤ p ∧ p ≤ 64) :
    |realD (resultD x p) - realD x| ≤ error2 x p
```

```lean
theorem Config.bounds {s p} (h : Config s p) : 24 ≤ p ∧ p ≤ 64
```

```lean
theorem vector_bound (e : Vec2) (x y : ℝ) (hx : |e.x| ≤ x) (hy : |e.y| ≤ y) :
    speed e ≤ Real.sqrt (x^2+y^2)
```

```lean
theorem triangle (v e : Vec2) (d : ℝ) (hd : 0 ≤ d) :
    speed (applyImpulse (applyImpulse ⟨0,0⟩ v d) e 1) ≤ d * speed v + speed e
```

```lean
theorem recurrence (V : ℕ → ℝ) (d B : ℝ) (hd : 0 ≤ d) (lt : d < 1)
    (step : ∀ n, V (n+1) ≤ d*V n+B) (n : ℕ) :
    V n ≤ d^n * V 0 + B*(1-d^n)/(1-d) ∧ V n ≤ max (V 0) (B/(1-d))
```

```lean
theorem impulse_squared {s x y j k p} (h : Impulse s x y j k p) :
    let v := vec x y
    let J := vec j k
    let a := opD .add j x
    let b := opD .add y k
    ∃ t e, runFuel 6 s = .ok t ∧
      represents t.memory (vx.eval s) (vy.eval s) (applyImpulse (applyImpulse v J 1) e 1) ∧
      |e.x| ≤ error2 a p ∧ |e.y| ≤ error2 b p ∧ speed e ≤ radius a b p ∧
      normSq (applyImpulse (applyImpulse v J 1) e 1) - normSq v =
        2 * dot v J + normSq J + 2 * dot (applyImpulse v J 1) e + normSq e
```

```lean
theorem damping_contraction {s x y l p} (h : Damping s x y l p)
    (hl : 0 ≤ realD (decoded32 l)) :
    let d := realD (decoded32 l)
    let v := vec x y
    let a := opD .mul x l
    let b := opD .mul l y
    ∃ t e z, runFuel 9 s = .ok t ∧ represents t.memory (bx.eval s) (byField.eval s) z ∧
      z = applyImpulse (applyImpulse ⟨0,0⟩ v d) e 1 ∧
      |e.x| ≤ error2 a p ∧ |e.y| ≤ error2 b p ∧ speed e ≤ radius a b p ∧
      speed z ≤ d * speed v + radius a b p ∧
      normSq z ≤ (d * speed v + radius a b p)^2 ∧
      (radius a b p < (1-d)*speed v → speed z < speed v)
```

```lean
theorem impulse_upper {s x y j k p} (h : Impulse s x y j k p) (B : ℝ)
    (bound : speed (vec j k) ≤ B) :
    let E := radius (opD .add j x) (opD .add y k) p
    ∃ t z, runFuel 6 s = .ok t ∧ represents t.memory (vx.eval s) (vy.eval s) z ∧
      speed z ≤ speed (vec x y) + B + E ∧
      normSq z - normSq (vec x y) ≤ 2 * speed (vec x y) * (B+E) + (B+E)^2
```

```lean
theorem repeated_updates (V mid : ℕ → ℝ) (d B E : ℝ) (hd : 0 ≤ d) (lt : d < 1)
    (imp : ∀ n, mid n ≤ V n+B) (damp : ∀ n, V (n+1) ≤ d*mid n+E) (n : ℕ) :
    V n ≤ d^n * V 0 + (d*B+E)*(1-d^n)/(1-d) ∧
    V n ≤ max (V 0) ((d*B+E)/(1-d))
```

