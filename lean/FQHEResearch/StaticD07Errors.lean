import FQHEResearch.StaticD07Margin

/-! Scalar inequalities in (D.50) and (D.51). E is the pair-count times
the trace bound. It is separate from the angular momentum M. -/

namespace FQHEResearch.StaticD07
noncomputable section

variable {E e a y F R : ℝ}

theorem estimate_lower (ha : 0 ≤ a) (hE : 0 ≤ E) (he : e ≤ E)
    (h : e - 2*E*a ≤ (1+a)^2 * F) : e - 4*E*a ≤ F := by
  apply le_of_mul_le_mul_left _ (show 0 < (1+a)^2 by positivity)
  refine le_trans ?_ h
  have h₁ := mul_nonneg (show 0 ≤ 2*a+a^2 by positivity) (sub_nonneg.mpr he)
  have h₂ : 0 ≤ (7*a^2+4*a^3)*E := by positivity
  linarith

theorem root_product (he : 0 ≤ e) (hE : e ≤ E) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hy : 0 ≤ y) :
    Real.sqrt ((1+a)*e) * Real.sqrt (E*y) ≤ E * Real.sqrt (2*y) := by
  have h₀ := he.trans hE
  rw [← Real.sqrt_mul (by positivity : 0 ≤ (1+a)*e)]
  have h : (1+a)*e ≤ 2*E := mul_le_mul (by linarith) hE he (by norm_num)
  calc
    _ ≤ Real.sqrt (2*E*(E*y)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right h (by positivity))
    _ = _ := by rw [show 2*E*(E*y) = E^2*(2*y) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq h₀]

theorem upper_square (he : 0 ≤ e) (hE : e ≤ E) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hy : 0 ≤ y) (hR : 1 ≤ R) :
    (Real.sqrt ((1+a)*e) + Real.sqrt (E*y)*R)^2 ≤
      (1-a)*e + error E (R^2) a y / 2 := by
  have h₀ := he.trans hE
  have h₁ := mul_le_mul (root_product he hE ha ha' hy) (show R ≤ R^2 by nlinarith)
    (by linarith : 0 ≤ R) (by positivity)
  rw [add_sq, Real.sq_sqrt (by positivity : 0 ≤ (1+a)*e), mul_pow,
    Real.sq_sqrt (by positivity : 0 ≤ E*y), error]
  linarith [mul_le_mul_of_nonneg_left hE ha]

theorem estimate_upper (he : 0 ≤ e) (hE : e ≤ E) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hy : 0 ≤ y) (hR : 1 ≤ R)
    (h : (1-a)*F ≤ (Real.sqrt ((1+a)*e) + Real.sqrt (E*y)*R)^2) :
    F ≤ e + error E (R^2) a y := by
  apply le_of_mul_le_mul_left _ (show 0 < 1-a by linarith)
  refine (h.trans (upper_square he hE ha ha' hy hR)).trans ?_
  have hp := error_nonneg (he.trans hE) (sq_nonneg R) ha hy
  rw [mul_add]
  exact add_le_add le_rfl (by nlinarith [mul_le_mul_of_nonneg_right ha' hp])

theorem estimate_abs (he : 0 ≤ e) (hE : e ≤ E) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hy : 0 ≤ y) (hR : 1 ≤ R)
    (hl : e - 2*E*a ≤ (1+a)^2 * F)
    (hu : (1-a)*F ≤ (Real.sqrt ((1+a)*e) + Real.sqrt (E*y)*R)^2) :
    |F-e| ≤ error E (R^2) a y := by
  refine abs_le.mpr ⟨?_, sub_le_iff_le_add'.mpr (estimate_upper he hE ha ha' hy hR hu)⟩
  have hp := he.trans hE
  have hh := estimate_lower ha hp hE hl
  have ht : 0 ≤ E*(2*R^2*(2*Real.sqrt (2*y)+y)) := by positivity
  unfold error
  linarith

end
end FQHEResearch.StaticD07
