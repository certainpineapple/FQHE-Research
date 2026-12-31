import FQHEResearch.StaticD05Chart

/-! The chart norm depends only on the pair-averaged polynomial. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane StaticD01 MvPolynomial
open scoped InnerProductSpace
noncomputable section

theorem chart_center (e : Fin 6) (f : P 4) : chart e (center e f) = chart e f := by
  have he : (chart e).comp (center e) = chart e := by
    apply ringHom_ext
    · intro c; simp [chart,center]
    · intro k
      have hs : chart e (X (flip e k)) = chart e (X k) := by
        by_cases h : k = (ends e).1 ∨ k = (ends e).2
        · rcases h with rfl | rfl <;> simp [flip,chart_X]
        rw [show flip e k = k from Equiv.swap_apply_of_ne_of_ne (not_or.mp h).1 (not_or.mp h).2]
      rw [RingHom.comp_apply,center_X,map_mul,map_add,hs,← two_mul,← mul_assoc,
        show chart e (C (1/2 : ℂ)) = C (1/2 : ℂ) from rotate_C _ _,mul_comm _ 2,
        show (2 : P 4) * C (1/2 : ℂ) = 1 from twice_half,one_mul]
  exact DFunLike.congr_fun he f

theorem chart_norm {d : ℕ} {e : Fin 6} {f : P 4} (h : Relative 4 d (center e f)) :
    scalar (chart e f) (chart e f) =
      ((‖tensor d (center e f)‖^2 / d.factorial : ℝ) : ℂ) := by
  rw [← chart_center e f,chart,calibrated_rotate _ h,StaticD06.pairing,
    tensor_adjoint _ (fun i j => chartMatrix e j i) (fun _ _ => rfl),rotate_comp,
    chart_product]
  change ⟪tensor d (center e f),tensor d (center e (center e f))⟫_ℂ / _ = _
  rw [center_twice,inner_self_eq_norm_sq_to_K]
  simp

theorem gaussian_center (e : Fin 6) (u : Sample 4) :
    gaussian (ends e).1 u (ends e).1 = (halfRoot : ℂ) * sample (u (ends e).1) := by
  have hn := neg_nonneg.mpr (Real.log_nonpos (u (ends e).1).1.prop.1 (u (ends e).1).1.prop.2)
  rw [gaussian,if_pos rfl,Real.sqrt_div hn,halfRoot,sample]
  push_cast
  ring

theorem chart_sample (e : Fin 6) (u : Sample 4) (k : Fin 4) :
    atSample u (chart e (X k)) = gaussian (ends e).1 u
      (if k = (ends e).1 ∨ k = (ends e).2 then (ends e).1 else k) := by
  rw [chart_X]
  split_ifs with h
  · simp [atSample,gaussian_center]
  simp [atSample,gaussian,(not_or.mp h).1,sample]

end
end FQHEResearch.StaticD05.Four
