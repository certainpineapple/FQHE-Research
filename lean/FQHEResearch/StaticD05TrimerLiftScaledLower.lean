import FQHEResearch.StaticD05ActualContactGram
import FQHEResearch.StaticD05CommonLiftAssembly
import FQHEResearch.StaticD05Three

/-! Actual north trimer energy bound on every scaled local lift,
including zero input and complex spectator coefficients. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD03 StaticD04 MvPolynomial
noncomputable section

theorem trimer_lift_scaled_lower {p d : ℕ} (hp : p=1 ∨ p=2)
    {f : P 3} (c : ℂ) {F : Wave 3} (hF : F∈Lifts d (c • f)) :
    ‖c‖^2*trimer p d f ≤ ∑ k, tripleEdge p k F := by
  by_cases hc : c=0
  · subst c
    simp only [norm_zero,zero_pow (by decide : 2≠0),zero_mul]
    exact Finset.sum_nonneg fun k _ => contact_nonneg _ _ _
  · have hF' : F∈Lifts d (C c*f) := by simpa only [C_mul'] using hF
    have hs := scalar_lifts c⁻¹ hF'
    have hx : C c⁻¹*(C c*f)=f := by
      rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
    rw [hx] at hs
    have he : factorWave (C c⁻¹) F=c⁻¹ • F := by
      funext w
      simp [factorWave,C_mul']
    rw [he] at hs
    have hm : trimer p d f ≤ ∑ k,tripleEdge p k (c⁻¹ • F) :=
      minimum_le (fun _ _ => Finset.sum_nonneg fun _ _ => contact_nonneg _ _ _) hs
    have hh (k : Fin 3) :
        tripleEdge p k (c⁻¹ • F) = ‖c⁻¹‖^2*tripleEdge p k F :=
      actual_contact_smul hp (edge_ne k) F c⁻¹
    simp only [hh,← Finset.mul_sum,norm_inv,inv_pow] at hm
    have hn : ‖c‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hc)
    have h := mul_le_mul_of_nonneg_left hm (sq_nonneg ‖c‖)
    rwa [← mul_assoc,mul_inv_cancel₀ hn,one_mul] at h

end
end FQHEResearch.StaticD05
