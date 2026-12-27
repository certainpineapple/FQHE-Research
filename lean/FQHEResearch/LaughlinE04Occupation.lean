import FQHEResearch.LaughlinE04Alternating
import Mathlib.Data.Real.Sqrt

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial
variable {n m r L d S : ℕ}

/-- Strictly increasing orbital indices in the window at fixed index sum. -/
abbrev Occupation (n L S : ℕ) := {e : Expo n // StrictMono e ∧ Fits L e ∧ ∑ i, e i = S}

instance : Fintype (Occupation n L S) :=
  Fintype.ofInjective
    (fun (e : Occupation n L S) (i : Fin n) =>
      (⟨e.val i, Nat.lt_succ_of_le (e.property.2.1 i)⟩ : Fin (L+1)))
    (by
      intro e f h
      apply Subtype.ext
      ext i
      exact congrArg Fin.val (congrFun h i))

abbrev Sector (n m L d : ℕ) := Occupation n L (m*n.choose 2 + d)

def normFactor (flux : ℕ) (e : Expo n) : ℝ :=
  ∏ i, (Real.sqrt (flux.choose (e i)))⁻¹

lemma normFactor_ne {flux : ℕ} (h : L ≤ flux) (e : Occupation n L S) :
    normFactor flux e.val ≠ 0 := by
  unfold normFactor
  apply prod_ne_zero_iff.mpr
  intro i _
  apply inv_ne_zero
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  exact_mod_cast Nat.choose_pos ((e.property.2.1 i).trans h)

lemma select_occupation (hm : m+1 = 2*r) {p : P n} (hp : p ∈ space n d)
    {e : Expo n} (he : coeff e (delta n ^ m * p) ≠ 0) (hf : Fits L e) :
    ∃ I : Sector n m L d, coeff I.val (delta n ^ m * p) ≠ 0 := by
  let σ := Tuple.sort (e : Fin n → ℕ)
  let f := e.mapDomain σ.symm
  have hfe (i) : f i = e (σ i) := by
    unfold f
    rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
  have hs := space_symm hp
  have hmono : StrictMono f := by
    intro i j hij
    rw [hfe, hfe]
    refine lt_of_le_of_ne (Tuple.monotone_sort (e : Fin n → ℕ) hij.le) ?_
    exact (distinct_exponents hm hs he).ne (σ.injective.ne hij.ne)
  have hdeg : ∑ i, f i = m*n.choose 2 + d := by
    simp_rw [hfe]
    rw [Equiv.sum_comp σ (fun i => e i), sum_exponents]
    exact ((delta_homogeneous n m).mul (space_homogeneous hp)) he
  refine ⟨⟨f,hmono,fun i => by rw [hfe]; exact hf _,hdeg⟩, ?_⟩
  intro hz
  apply he
  rw [coeff_permute hs σ.symm e, hz, mul_zero]

end FQHEResearch.LaughlinE04
