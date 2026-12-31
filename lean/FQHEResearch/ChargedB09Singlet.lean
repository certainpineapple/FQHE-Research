import FQHEResearch.ChargedB09Reduce

/-! Four electronic probes for spin zero. An ordinary four-column
minor is evaluated first when the other side contains the promoted
orbital. Moving four columns past four others is an even permutation. -/

namespace FQHEResearch.ChargedB09

abbrev Half := List ℕ
abbrev Probe := Half × Half

def p0 : Probe := ([8,4,1,0],[9,13,16,17])
def p1 : Probe := ([7,4,1,0],[10,13,16,17])
def p2 : Probe := ([7,5,1,0],[9,13,16,17])
def p3 : Probe := ([8,5,1,0],[9,12,16,17])

def lastColumn (k : ℕ) (a : Half) (h : ℕ) : List Term :=
  match a with
  | [] => minor k [] h
  | e :: es =>
    wedge (minor k es h) (column k e false) ++
    (if h == 0 then [] else wedge (minor k es (h-1)) (column k e true))

def oneSide (k : ℕ) (a b : Half) :=
  contract (lastColumn k a 1) (minor k b 0)

def single (k : ℕ) (p : Probe) : List Term :=
  oneSide k p.1 p.2 ++ oneSide k p.2 p.1

def ordinary (p : Probe) : List Term := block 2 p.1 p.2 0 0

/-- Sparse signed coefficients. One word per key, one signed
magnitude per value. Decimal conversion is avoided for large blocks. -/
def unpack (w : ℕ) : ℕ → ℕ → List Term
  | 0, _ => []
  | n+1, x =>
    let t := x % (1 <<< w)
    let z : ℤ := (t >>> 41 : ℕ)
    (t % (1 <<< 40), if (t >>> 40) % 2 == 0 then z else -z) ::
      unpack w n (x >>> w)

def scale (c : ℤ) (a : List Term) := a.map fun p => (p.1,c*p.2)

def test (a b c d : List Term) :=
  scale 555653 a ++ scale 2038020 b ++ scale 24059 c ++ scale 35035 d

/-- Transpose of the raising action. Bits 0..3 and 4..9 are ordinary,
bits 10..13+2k are the higher shell. -/
def trans (k q : ℕ) : List Term :=
  (List.range (13+2*k)).filterMap fun j =>
    if j != 3 && j != 9 && (q >>> j) % 4 == 1 then
      some (q + (1 <<< j), ((orbit j+1 : ℕ) : ℤ))
    else none

def correction (k : ℕ) (u : List Term) :=
  u.flatMap fun t => scale t.2 (trans k t.1)

def identity (k : ℕ) (m : ℤ) (u a b c d : List Term) :=
  combine (scale m ((test a b c d).map fun t => (t.1 / 65536,t.2)) ++ correction k u) == []

end FQHEResearch.ChargedB09
