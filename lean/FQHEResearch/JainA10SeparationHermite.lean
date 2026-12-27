import FQHEResearch.JainA10SeparationMatrix

/-! Bijectivity of the confluent matrix (A.12), with physical
row and column labels and the binomial normalizations intact. -/

open Polynomial
namespace FQHEResearch.JainA10Separation
noncomputable section
open Matrix
variable {ι : Type*} [Fintype ι] {a d r : ℕ} {z : ι → ℂ}

theorem transpose_bijective (hz : Function.Injective z)
    (ha : a = Fintype.card ι * r) (hd : a ≤ d) (hr : r ≤ d) :
    Function.Bijective (hermiteB d a r z)ᵀ.mulVecLin := by
  have hi : Function.Injective (hermiteB d a r z)ᵀ.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    rw [mulVecLin_apply] at hv
    funext l
    have h : dualPoly d v = 0 := by
      apply zero_of_jets (r:=r) hz
      · intro i j
        rw [dualPoly_jet z hr, hv]
        simp
      · rw [← ha]
        exact lt_of_le_of_lt (dualPoly_degree d v) (by have := l.isLt; omega)
    have hc := dualPoly_coeff d v l
    rw [h, coeff_zero] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left (choose_ne (l.isLt.le.trans hd))
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  simp [Module.finrank_fintype_fun_eq_card,ha]

theorem hermite_bijective (hz : Function.Injective z)
    (ha : a = Fintype.card ι * r) (hd : a ≤ d) (hr : r ≤ d) :
    Function.Bijective (hermiteB d a r z).mulVecLin := by
  classical
  have hi : Function.Injective (hermiteB d a r z).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    rw [mulVecLin_apply] at hv
    funext b
    obtain ⟨u,hu⟩ := (transpose_bijective hz ha hd hr).2 (Pi.single b 1)
    rw [mulVecLin_apply, mulVec_transpose] at hu
    have h := dotProduct_mulVec u (hermiteB d a r z) v
    rw [hv,hu,single_dotProduct,one_mul,dotProduct_zero] at h
    exact h.symm
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  simp [Module.finrank_fintype_fun_eq_card,ha]

/-- At a distinct set of centres all a jets can be read off from
the first a coefficients of the combined polynomial. -/
theorem recover_columns (hz : Function.Injective z)
    (ha : a = Fintype.card ι * r) (hd : a ≤ d) (hr : r ≤ d)
    (c : ι × Fin r → ℂ)
    (hc : X^a ∣ ∑ i, ∑ j : Fin r, C (c (i,j)) * jetColumn d j.val (z i)) : c = 0 := by
  apply (hermite_bijective hz ha hd hr).1
  rw [map_zero,mulVecLin_apply]
  funext l
  have h := X_pow_dvd_iff.mp hc _ l.isLt
  simp only [finset_sum_coeff, coeff_C_mul] at h
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [hermiteB_entry z hd]
  simpa only [mul_comm,Pi.zero_apply] using h

end
end FQHEResearch.JainA10Separation
