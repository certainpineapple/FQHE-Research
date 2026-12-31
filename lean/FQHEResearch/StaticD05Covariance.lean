import FQHEResearch.StaticD05Center

/-! An internal contact has no dependence on the separation oscillator.
We verify this in the generating linear substitutions. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

variable {t : Fin 7} {e : Fin 6} {k d : ℕ} {f : P 4}

theorem average_left (e : Fin 6) (A : Change) (i j) :
    compose (average e) A i j = (A i j + A (flip e i) j)/2 := by
  simp [compose,average,div_eq_mul_inv,add_mul,Finset.sum_add_distrib]
  ring

theorem flip_damp (he : Inside t e) (a : ℝ) (i j) :
    damp t a (flip e i) j = damp t a i (flip e j) := by
  have h (k) : along t (flip e k) = along t k := by
    by_cases hi : k = (ends e).1
    · rw [hi,flip,Equiv.swap_apply_left,internal_scale he]
    by_cases hj : k = (ends e).2
    · rw [hj,flip,Equiv.swap_apply_right,internal_scale he]
    rw [flip,Equiv.swap_apply_of_ne_of_ne hi hj]
  have h' : flip e i = j ↔ i = flip e j :=
    ⟨fun h => by rw [← h,flip_twice],fun h => by rw [h,flip_twice]⟩
  simp only [damp,h',h i,along_symm t i (flip e j),h j,along_symm t j i]

theorem center_commute (he : Inside t e) (a : ℝ) (f : P 4) :
    rotate (damp t a) (center e f) = center e (rotate (damp t a) f) := by
  rw [center,rotate_comp,rotate_comp]
  congr 2
  funext i j
  have hr : compose (damp t a) (average e) i j = compose (average e) (damp t a) j i := by
    apply Finset.sum_congr rfl
    intro k _
    rw [average_symm e k j,damp_symm t a i k,mul_comm]
  rw [hr,average_left,average_left,flip_damp he,damp_symm t a i j,
    damp_symm t a i (flip e j)]

def diff (e : Fin 6) : P 4 →ₗ[ℂ] P 4 :=
  (pderiv (ends e).2).toLinearMap - (pderiv (ends e).1).toLinearMap

theorem diff_apply (e : Fin 6) (f : P 4) :
    diff e f = pderiv (ends e).2 f - pderiv (ends e).1 f := rfl

theorem diff_commute (he : Inside t e) (a : ℝ) (f : P 4) :
    diff e (rotate (damp t a) f) = C (a : ℂ)*rotate (damp t a) (diff e f) := by
  rw [diff_apply,diff_apply,chain_rule,chain_rule,← Finset.sum_sub_distrib]
  have h (i) : damp t a i (ends e).2 - damp t a i (ends e).1 =
      (if i = (ends e).2 then a else 0) - (if i = (ends e).1 then a else 0) := by
    unfold damp
    rw [along_symm t i (ends e).1,along_symm t i (ends e).2,internal_scale he]
    ring
  simp_rw [← sub_mul,← map_sub,← Complex.ofReal_sub,h]
  have eval (k : Fin 4) : (∑ i, C (((if i = k then a else 0 : ℝ) : ℂ)) *
      rotate (damp t a) (pderiv i f)) = C (a : ℂ) * rotate (damp t a) (pderiv k f) := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [if_pos rfl]
    · intro i _ hi; simp [hi]
  simp only [Complex.ofReal_sub,map_sub,sub_mul,Finset.sum_sub_distrib,eval,mul_sub]

theorem Mode.centered (he : Inside t e) (h : Mode t k f) : Mode t k (center e f) := by
  rw [Mode,center_commute he,h,map_mul,show ∀ a, center e (C a) = C a by simp [center]]

theorem Mode.lower (he : Inside t e) (h : Mode t (k+1) f) : Mode t k (diff e f) := by
  have hd := diff_commute he (1/4) f
  rw [h, C_mul',map_smul,← C_mul',pow_succ',Complex.ofReal_mul,map_mul,mul_assoc] at hd
  have hn : C (((1/4 : ℝ) : ℂ)) ≠ (0 : P 4) := by simp
  letI : NoZeroDivisors (P 4) := finiteMvPolynomial_noZeroDivisors ℂ 4
  exact mul_left_cancel₀ hn hd.symm

end
end FQHEResearch.StaticD05.Four
