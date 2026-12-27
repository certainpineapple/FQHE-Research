import FQHEResearch.JainA05RankStabilityLocalDet
import FQHEResearch.JainA05RankStabilityFullTensor

/-! Paper I, §11. Recover all components of the cleared external
tensor from its ordinary monomial coefficients, using B01. -/

namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA02RelativeIdeal

variable {a n p q : ℕ} {E M : Type*} [AddCommGroup E] [Module ℂ E] [Fintype M]

noncomputable def external (p q L : ℕ) (X : Wedge a (q+1) → E)
    (d : Fin (q+1) →₀ ℕ) : E :=
  ∑ T, MvPolynomial.coeff d (localDet p (fun i => clearedPair p q L (pick T i))) • X T

theorem external_injective (L : ℕ) (ha : 2 ≤ a) (hp : 1 ≤ p) (hm : a-2+4 ≤ q+1)
    (X : Wedge a (q+1) → ℂ) (h : ∀ d, external p q L X d = 0) : X = 0 := by
  let v := rowCoords L ha hp hm
  have hz : ∑ T, X T • encode v T = 0 := by
    apply chargedPowerLiteralProjection_injective p (a-2) q hp hm
    rw [map_zero, map_sum]
    apply MvPolynomial.ext
    intro d
    simp only [map_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_zero, smul_eq_mul]
    simp only [external, localDet_cleared L ha hp hm, smul_eq_mul] at h
    exact (Finset.sum_congr rfl fun T _ => mul_comm _ _).trans (h d)
  funext U
  have he := congrArg (decode (rowRead L hp hm) U) hz
  simpa [map_sum, v, clearedWedge_eval] using he

theorem external_span (L : ℕ) (ha : 2 ≤ a) (hp : 1 ≤ p) (hm : a-2+4 ≤ q+1)
    (X : Wedge a (q+1) → E) :
    Submodule.span ℂ (Set.range (external p q L X)) = Submodule.span ℂ (Set.range X) := by
  apply le_antisymm
  · let U := Submodule.span ℂ (Set.range X)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨d,rfl⟩
    exact U.sum_mem fun T _ => U.smul_mem _ (Submodule.subset_span ⟨T,rfl⟩)
  · let U := Submodule.span ℂ (Set.range (external p q L X))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨T,rfl⟩
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U (X T)).mp
    intro f hf
    have he (d) : f (external p q L X d) = 0 :=
      (U.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span ⟨d,rfl⟩)
    have hz : f ∘ X = 0 := by
      apply external_injective L ha hp hm
      intro d
      simpa only [external, map_sum, map_smul, Function.comp_apply] using he d
    exact congrFun hz T

noncomputable def measured (q p s L : ℕ) (parts : M → List ℕ+)
    (P : Finset (Fin (2*n)) → E) :=
  external p q L (fun T : Wedge (n+(p*s+L)) (q+1) => fullTensor p parts P T.val)

/-- No rank premise on either the internal determinant or the
external row action. The shell bound supplies B01's size bound. -/
theorem measured_span (s t L : ℕ) (hp : 1 ≤ p) (hL : L = t+s-p*s.choose 2+1)
    (hn : (p+1)*s + L + 2 ≤ n) (hq : q+1+s = 2*n)
    (parts : M → List ℕ+) (P : Finset (Fin (2*n)) → E)
    (hcard : ∀ a, P a ≠ 0 → a.card = s)
    (hgrade : ∀ a, P a ≠ 0 → weight rowWeight a + p*s.choose 2 = t+s) :
    Submodule.span ℂ (Set.range (measured q p s L parts P)) =
      Submodule.span ℂ (Set.range P) := by
  have hn' := hn
  rw [Nat.add_mul, Nat.one_mul] at hn'
  unfold measured
  rw [external_span L (by omega) hp (by omega)]
  let X := fullTensor (c := p*s+L) p parts P
  calc
    _ = Submodule.span ℂ (Set.range X) := by
      apply le_antisymm
      · apply Submodule.span_mono
        rintro _ ⟨T,rfl⟩
        exact ⟨T.val,rfl⟩
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨T,rfl⟩
        by_cases hc : T.card = q+1
        · exact Submodule.subset_span ⟨⟨T,hc⟩,rfl⟩
        · have hz : X T = 0 := fullTensor_card p s parts P hcard T (by omega)
          rw [hz]
          exact Submodule.zero_mem _
    _ = _ := fullTensor_span p s t (by rw [← hL]; exact hn) parts P hgrade

end FQHEResearch.JainA05RankStability.Exterior
