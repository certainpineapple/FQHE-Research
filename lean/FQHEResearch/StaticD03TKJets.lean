import FQHEResearch.StaticD03TKBlocks

/-! TK appendix §5. Evaluate the two Wronskians directly on Slater
orbitals. With a spectator present, contract that orbital with its metric.
All monomial integrations are exact Gaussian moments. -/

namespace FQHEResearch.StaticD03.TK

abbrev Orb := ℕ × ℕ
abbrev Pair := Orb × Orb
abbrev Triple := Orb × Orb × Orb
abbrev Term := ℕ × ℕ × ℤ

/-- At degree three every r is at most 3 + 3. -/
def orbitals : List Orb := [0,1].flatMap fun l => (List.range 7).map (l, ·)

def pairs : List Pair := orbitals.flatMap fun i => orbitals.filterMap fun j =>
  if 7*i.1+i.2 < 7*j.1+j.2 ∧ i.2+j.2 = 1+i.1+j.1 then some (i,j) else none

def triples : List Triple := orbitals.flatMap fun i => orbitals.flatMap fun j =>
  if 7*i.1+i.2 < 7*j.1+j.2 then orbitals.filterMap fun k =>
    if 7*j.1+j.2 < 7*k.1+k.2 ∧ i.2+j.2+k.2 = 3+i.1+j.1+k.1 then some (i,j,k) else none
  else []

def pair (j : Fin 6) := pairs.getD j.val default
def triple (i : Fin 19) := triples.getD i.val default

/-- z^r or z^r z̄ - r z^(r-1). -/
def orbit (i : Orb) : List Term :=
  if i.1 = 0 then [(i.2, 0, 1)] else [(i.2, 1, 1), (i.2-1, 0, -(i.2 : ℤ))]

/-- (∂p_i)p_j - p_i(∂p_j), with the bar derivative selected by true. -/
def jet (bar : Bool) (p : Pair) : List Term :=
  (orbit p.1).flatMap fun (a,b,v) => (orbit p.2).map fun (c,d,w) =>
    if bar then (a+c, b+d-1, ((b : ℤ)-d)*v*w)
    else (a+c-1, b+d, ((a : ℤ)-c)*v*w)

/-- Gaussian moment with the common denominator 2^16 cleared.
The radial degree b+c is at most 2 + 6 + 6. -/
def moment (x y : Term) : ℤ :=
  let (a,b,v) := x
  let (c,d,w) := y
  if a+d = b+c then v*w*(Nat.factorial (b+c) : ℤ)*2^(16-(b+c)) else 0

def bare (p q : Pair) : ℤ :=
  ([false,true].map fun t => ((jet t p).map fun x =>
    ((jet t q).map fun y => moment x y).sum).sum).sum

def cofactors (u : Triple) : List (Orb × Pair × ℤ) :=
  let (i,j,k) := u
  [(i,(j,k),1), (j,(i,k),-1), (k,(i,j),1)]

def threeBare (u v : Triple) : ℤ :=
  ((cofactors u).map fun (o,p,s) => ((cofactors v).map fun (o',q,t) =>
    if o = o' then s*t*Nat.factorial o.2 * bare p q else 0).sum).sum

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

theorem dimensions : triples.length = 19 ∧ pairs.length = 6 := by decide +kernel

theorem metric_north : ∀ i, g i = (Nat.factorial (triple i).1.2 : ℤ) *
    Nat.factorial (triple i).2.1.2 * Nat.factorial (triple i).2.2.2 := by decide +kernel

theorem metric_south : ∀ i, h i = (Nat.factorial (pair i).1.2 : ℤ) *
    Nat.factorial (pair i).2.2 := by decide +kernel

theorem only_low_triple : ∀ i, ((triple i).1.1 + (triple i).2.1.1 +
    (triple i).2.2.1 = 0 ↔ i = 0) := by decide +kernel

theorem only_low_pair : ∀ j, ((pair j).1.1 + (pair j).2.1 = 0 ↔ j = 0) := by decide +kernel

theorem bare_normalization : bare (pair 0) (pair 0) = 2^16 := by decide +kernel

theorem south_contact : ∀ i j, bare (pair i) (pair j) = 2^14 * south i j := by decide +kernel

theorem north_contact : ∀ i j, threeBare (triple i) (triple j) =
    2^14 * north i j := by decide +kernel

end FQHEResearch.StaticD03.TK