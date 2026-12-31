import FQHEResearch.StaticD05Realize

/-! Substitution at the pair center is second quantization of
averaging the two coordinates. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

def flip (e : Fin 6) := Equiv.swap (ends e).1 (ends e).2

def average (e : Fin 6) : Change := fun i j =>
  ((if i = j then 1 else 0) + (if flip e i = j then 1 else 0))/2

def center (e : Fin 6) := rotate (average e)

theorem flip_twice (e : Fin 6) (i : Fin 4) : flip e (flip e i) = i := by simp [flip]

theorem average_symm (e : Fin 6) (i j : Fin 4) : average e i j = average e j i := by
  have he : flip e i = j ↔ flip e j = i :=
    ⟨fun h => by rw [← h,flip_twice],fun h => by rw [← h,flip_twice]⟩
  simp only [average,he, @eq_comm _ i j]

theorem center_X (e : Fin 6) (i : Fin 4) :
    center e (X i) = C (1/2 : ℂ) * (X i + X (flip e i)) := by
  rw [center,rotate_X,coordinate]
  simp only [average,div_eq_mul_inv,add_mul,Complex.ofReal_add,map_add,
    Finset.sum_add_distrib,ite_mul,zero_mul,one_mul]
  simp [mul_add,apply_ite]

theorem center_line (e : Fin 6) : center e (line e) = 0 := by
  rw [line,JainDifferencePrime.difference,map_sub,center_X,center_X]
  simp [flip,add_comm]

theorem center_twice (e : Fin 6) (f : P 4) : center e (center e f) = center e f := by
  have he : (center e).comp (center e) = center e := by
    apply ringHom_ext
    · intro a; simp [center]
    · intro i
      rw [RingHom.comp_apply,center_X,map_mul,map_add,center_X,center_X,flip_twice,
        show center e (C (1/2 : ℂ)) = C (1/2 : ℂ) by simp [center]]
      have h : (2 : P 4)*C (1/2 : ℂ) = 1 := twice_half
      linear_combination (C (1/2 : ℂ)*(X i+X (flip e i)))*h
  exact DFunLike.congr_fun he f

theorem center_relative_grade {f : P 4} {d : ℕ} (e : Fin 6) (h : Relative 4 d f) :
    Relative 4 d (center e f) := by
  induction h with
  | const a => rw [center,rotate_C]; exact .const _
  | zero => rw [map_zero]; exact .zero _
  | add _ _ a b => rw [map_add]; exact a.add b
  | step i j _ h =>
    rw [map_mul,map_sub,center_X,center_X]
    convert ((h.step i j).add (h.step (flip e i) (flip e j))).scale (1/2) using 1
    ring

theorem center_contraction (e : Fin 6) (d : ℕ) (f : P 4) :
    ‖tensor d (center e f)‖ ≤ ‖tensor d f‖ := by
  have he := tensor_adjoint _ _ (average_symm e) d (center e f) f
  change @inner ℂ _ _ (tensor d (center e (center e f))) (tensor d f) =
    @inner ℂ _ _ (tensor d (center e f)) (tensor d (center e f)) at he
  rw [center_twice] at he
  have hn := norm_inner_le_norm (𝕜 := ℂ) (tensor d (center e f)) (tensor d f)
  rw [he] at hn
  have hr : ‖tensor d (center e f)‖^2 ≤ ‖tensor d (center e f)‖ * ‖tensor d f‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (Complex.re_le_norm _).trans hn
  nlinarith [norm_nonneg (tensor d f)]

end
end FQHEResearch.StaticD05.Four
