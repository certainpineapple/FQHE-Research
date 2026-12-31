import FQHEResearch.ChargedB09States
import FQHEResearch.ChargedB09Dot
import FQHEResearch.ChargedB09S0
import FQHEResearch.ChargedB09S2

/-! Two ordinary singlets and one singlet with a single promotion.
The orbital check recovers the three holes explicitly. -/

namespace FQHEResearch.ChargedB09
open States

def holesCheck (r : ℕ) : Bool :=
  match (List.range 10).filter (fun j => (r >>> j) % 2 == 0),
      (List.range 8).filter (fun j => (r >>> (10+j)) % 2 == 1) with
  | [a,b,c],[i] =>
    decide (a < b ∧ b < c ∧ c < 10 ∧ i < 4+2*2 ∧
      r = 1023 - 2^a - 2^b - 2^c + 2^(10+i) ∧
      15 + level 2 a + level 2 b + level 2 c + i + 0 =
        12 + orbit a + orbit b + orbit c + 2)
  | _,_ => false

theorem c_weight {K : Type*} [CommRing K] : SingleWeight 2 0 (ket K c) := by
  have hh : c.all (fun t => holesCheck t.1) = true := by decide +kernel
  intro r hr
  obtain ⟨t,ht,rfl⟩ := ket_support hr
  have he : holesCheck t.1 = true := List.all_eq_true.mp hh t ht
  unfold holesCheck at he
  split at he
  · exact ⟨_,_,_,_,of_decide_eq_true he⟩
  · contradiction

def triple {K : Type*} [CommRing K] (f : Probe → List Term) (v : List Term) : K × K × K :=
  (pairing (liftRows (ket K v)) (f p0),pairing (liftRows (ket K v)) (f p1),
    pairing (liftRows (ket K v)) (f p2))

variable {K : Type*} [CommRing K]

theorem visible_a : triple (K := K) ordinary a = (-367500,122500,1085000) := by
  rw [triple,S0.read0,S0.read1,S0.read2,← dot_eq,← dot_eq,← dot_eq,
    show dot S0.r0 a = -367500 by decide +kernel,
    show dot S0.r1 a = 122500 by decide +kernel,
    show dot S0.r2 a = 1085000 by decide +kernel]
  norm_cast

theorem visible_b : triple (K := K) ordinary b = (-29645000,490000,43190000) := by
  rw [triple,S0.read0,S0.read1,S0.read2,← dot_eq,← dot_eq,← dot_eq,
    show dot S0.r0 b = -29645000 by decide +kernel,
    show dot S0.r1 b = 490000 by decide +kernel,
    show dot S0.r2 b = 43190000 by decide +kernel]
  norm_cast

theorem visible_c : triple (K := K) (single 2) c =
    (-685020000,-493920000,-4938360000) := by
  rw [triple,S2.read0,S2.read1,S2.read2,← dot_eq,← dot_eq,← dot_eq,
    show dot S2.r0 c = -685020000 by decide +kernel,
    show dot S2.r1 c = -493920000 by decide +kernel,
    show dot S2.r2 c = -4938360000 by decide +kernel]
  norm_cast

end FQHEResearch.ChargedB09
