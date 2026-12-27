import FQHEResearch.JainA05RankStabilityTruncation

/-! Paper I, §11. The exact finite power-word expansion of the
original Jain state, including both differential determinants. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA02RelativeIdeal JainA01OriginalHamiltonian JainA02OriginalEq13

variable {N q r p k L : ℕ}

noncomputable def actualTerm (e : Split N q r) (R : Fin (N+1) → Row)
    (p t L : ℕ) (a : Exp q) (u : List ℕ+) : P r :=
  ∑ S : BlockRows (N+1) (r+1), orientation S.val •
    coeff a (detOn (adjusted L (degreeWord u) ∘ R ∘ outside e S) (outWord q (r+1) p u)) •
      homogeneousComponent t (detOn (R ∘ inside S) (inWord r p u))

theorem cleared_truncate (e : Split N q r) (R : Fin (N+1) → Row) (hp : 1 ≤ p)
    (w : Fin (N+1) → ℕ) (hR : ∀ i, RowGrade (R i) (w i)) (t : ℕ)
    (hL : L = t+(r+1)-p*(r+1).choose 2+1) (a : Exp q) :
    (∑ d ∈ (K e p).support, homogeneousComponent t (coefficient e a
      (rename (outIdx e) (W q ^ L) * determinant R (degreeInput e p d)))) =
    ∑ d ∈ Finset.range L, homogeneousComponent t (coefficient e a
      (rename (outIdx e) (W q ^ L) * determinant R (degreeInput e p d))) := by
  by_cases h : constantExp q L ≤ a
  · have he : a = constantExp q L + (a-constantExp q L) := (add_tsub_cancel_of_le h).symm
    rw [he]
    simp only [coefficient_W]
    exact truncate e R hp w hR t hL _
  · have hz (F) : coefficient e a (rename (outIdx e) (W q ^ L) * F) = 0 := by
      change coeff _ (separate e _) = _
      rw [separate_W]
      change coeff a (monomial (constantExp q L) 1 * _) = 0
      rw [coeff_monomial_mul', if_neg h]
    simp only [hz,map_zero,Finset.sum_const_zero]

theorem expanded_slice (e : Split N q r) (R : Fin (N+1) → Row) (hp : 1 ≤ p)
    (w : Fin (N+1) → ℕ) (hR : ∀ i, RowGrade (R i) (w i)) (t : ℕ)
    (hL : L = t+(r+1)-p*(r+1).choose 2+1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, slice t (clear L (separate e (localDet p R))) a =
      c • ∑ d ∈ Finset.range L, ∑ u ∈ compositions d, amplitude p u • actualTerm e R p t L a u := by
  obtain ⟨c,hc,he⟩ := degreeInput_sum e p
  refine ⟨c * layoutPhase e, mul_ne_zero hc (layoutPhase_ne _), ?_⟩
  intro a
  rw [← separate_W]
  change homogeneousComponent t (coefficient e a (rename (outIdx e) (W q ^ L) *
    detOn R ((chargedVandermonde : P N)^p))) = _
  rw [← determinant_apply, he, map_smul, map_sum, mul_smul_comm, Finset.mul_sum, map_smul,
    map_sum, map_smul, map_sum, cleared_truncate e R hp w hR t hL, ← smul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [cleared_degree e R hp (Finset.mem_range.mp hd), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [actualTerm, degreeWord_composition _ _ hu, smul_comm (layoutPhase e)]
  simp only [map_smul,map_sum]

noncomputable def shellBasis (k p : ℕ) : Fin (JainA02OriginalEq13.N k+1) → Row :=
  clearedPair (a:=k+3) p (2*(k+3)-1) 0

theorem physicalNative_expanded (e : Split (JainA02OriginalEq13.N k) q r) (hp : 1 ≤ p) (t : ℕ)
    (hL : L = t+(r+1)-p*(r+1).choose 2+1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, slice t (clear L (separate e (physicalNative k p))) a =
      c • ∑ d ∈ Finset.range L, ∑ u ∈ compositions d, amplitude p u •
        actualTerm e (shellBasis k p) p t L a u := by
  obtain ⟨b,hb,he⟩ := native_ordered k hp
  obtain ⟨c,hc,hs⟩ := expanded_slice e (shellBasis k p) hp (rowWeight (n:=k+3))
    (fun i => clearedPair_grade (n:=k+3) p (2*(k+3)-1) 0 i) t hL
  refine ⟨b*c,mul_ne_zero hb hc,?_⟩
  intro a
  have hm (F) : slice t (clear L (separate e (b • F))) a =
      b • slice t (clear L (separate e F)) a := by
    rw [← separate_W,← separate_W,mul_smul_comm]
    change homogeneousComponent t (coefficient e a (b • _)) =
      b • homogeneousComponent t (coefficient e a _)
    rw [map_smul,map_smul]
  rw [he,hm,← smul_smul]
  exact congrArg (b • ·) (hs a)

end FQHEResearch.JainA05RankStability.Exterior
