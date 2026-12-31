import FQHEResearch.StaticD06Observations

/-! Least-squares identity on an affine lift. The minimizing value
can be nonzero. The proof uses all real line variations. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

theorem nonnegative_line {a b : ℝ} (hb : 0 ≤ b) (h : ∀ t : ℝ, 0 ≤ t*a+t^2*b) : a = 0 := by
  let d := b+1
  have hd : 0 < d := by unfold d; linarith
  have he : (-a/d)*a + (-a/d)^2*b = -(a^2/d^2) := by
    field_simp
    unfold d
    ring
  by_contra ha
  have hp := div_pos (sq_pos_of_ne_zero ha) (sq_pos_of_pos hd)
  have ht := h (-a/d)
  rw [he] at ht
  linarith

theorem norm_line {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (x y : V) (t : ℝ) :
    ‖x + (t:ℂ) • y‖^2 = ‖x‖^2 + t * (‖x+y‖^2 - ‖x‖^2 - ‖y‖^2) + t^2 * ‖y‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ) x y,inner_smul_right,
    norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hr (z : ℂ) : RCLike.re ((t:ℂ)*z) = t * RCLike.re z := by
    change ((t:ℂ)*z).re = t * z.re
    simp
  rw [hr]
  ring

def Along (F G : Wave 4) (t : ℝ) (Q : Wave 4 → ℝ) :=
  Q (F + (t:ℂ) • G) = Q F + t * (Q (F+G) - Q F - Q G) + t^2 * Q G

variable {F G : Wave 4} {t : ℝ}

theorem along_sum {α : Type*} (s : Finset α) (Q : α → Wave 4 → ℝ)
    (h : ∀ i ∈ s, Along F G t (Q i)) : Along F G t (fun Y => ∑ i ∈ s, Q i Y) := by
  unfold Along at *
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h

theorem contact_line (p M : ℕ) (e : Edge) (F G : Wave 4) (t : ℝ) :
    Along F G t (oscillatorContact p M e) := by
  unfold oscillatorContact
  refine along_sum _ (fun q Y => ∑ c, ∑ i, scale p * jetFactor p q i *
    fockMass (outgoing M q c) (outputRow e q c i Y)) fun q _ => ?_
  refine along_sum _ (fun c Y => ∑ i, scale p * jetFactor p q i *
    fockMass (outgoing M q c) (outputRow e q c i Y)) fun c _ => ?_
  refine along_sum _ (fun i Y => scale p * jetFactor p q i *
    fockMass (outgoing M q c) (outputRow e q c i Y)) fun i _ => ?_
  simp only [Along,fockMass,map_add,map_smul]
  rw [norm_line]
  ring

theorem stationary (Q : Wave 4 → ℝ) (hg : 0 ≤ Q G)
    (h : ∀ t : ℝ, Along F G t Q) (hm : ∀ t : ℝ, Q F ≤ Q (F+(t:ℂ) • G)) :
    Q (F+G) - Q F = Q G := by
  apply sub_eq_zero.mp
  apply nonnegative_line hg
  intro t
  have ht := hm t
  rw [h t,add_assoc] at ht
  exact (le_add_iff_nonneg_right _).mp ht

end
end FQHEResearch.StaticD06
