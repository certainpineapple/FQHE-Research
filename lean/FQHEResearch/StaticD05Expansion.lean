import FQHEResearch.StaticD05Residual
import FQHEResearch.StaticD05Select

/-! Decompose each generating difference into its longitudinal part
and a transverse linear form in the internal ideal. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

theorem damp_X (t : Fin 7) (a : ℝ) (i : Fin 4) :
    rotate (damp t a) (X i) =
      C (a : ℂ)*X i + C ((1-a : ℝ) : ℂ)*rotate (along t) (X i) := by
  rw [rotate_X,rotate_X]
  simp [coordinate,damp,add_mul,Finset.sum_add_distrib,Finset.mul_sum,
    mul_assoc,apply_ite]

theorem longitudinal (t : Fin 7) (f : P 4) : Mode t 0 (rotate (along t) f) := by
  have ha : along t = damp t 0 := by funext i j; simp [damp]
  unfold Mode
  rw [ha,rotate_comp,damp_comp]
  simp

theorem transverse_mode (t : Fin 7) (i j : Fin 4) :
    Mode t 1 ((X j-X i) - rotate (along t) (X j-X i)) := by
  have h : rotate (damp t (1/4)) (rotate (along t) (X j-X i)) =
      rotate (along t) (X j-X i) := by
    simpa only [Mode,pow_zero,Complex.ofReal_one,map_one,one_mul] using
      longitudinal t (X j-X i : P 4)
  unfold Mode
  rw [map_sub,h,map_sub,map_sub,damp_X,damp_X,pow_one,Complex.ofReal_sub,
    Complex.ofReal_one,map_sub,map_one]
  ring

inductive Expanded (t : Fin 7) (d : ℕ) : P 4 → Prop
  | atom {k : ℕ} {f : P 4} :
      k ≤ d → Relative 4 d f → Deep t k f → Mode t k f → Expanded t d f
  | add {f g : P 4} : Expanded t d f → Expanded t d g → Expanded t d (f+g)

variable {t : Fin 7} {d : ℕ} {f g : P 4}

theorem Expanded.step (h : Expanded t d f) (i j : Fin 4) :
    Expanded t (d+1) ((X j-X i)*f) := by
  let u : P 4 := X j-X i
  let v := rotate (along t) u
  have ht : Relative 4 1 (u-v) ∧ Deep t 1 (u-v) := by
    have he : u-v = residual t j - residual t i := by
      dsimp [v,u]
      rw [map_sub,rotate_X,rotate_X,residual_eq,residual_eq]; ring
    rw [he]
    exact ⟨(residual_order t j).1.sub (residual_order t i).1,
      (residual_order t j).2.sub (residual_order t i).2⟩
  have hv : Relative 4 1 v := by
    have hu : Relative 4 1 u := by simpa [u] using relative_difference_pow i j 1
    simpa using hu.sub ht.1
  induction h with
  | add _ _ a b => rw [mul_add]; exact a.add b
  | @atom k f hk hf hdeep hm =>
    change Expanded t (d+1) (u*f)
    rw [show u*f = f*v + f*(u-v) by ring]
    apply Expanded.add
    · exact .atom (k := k+0) (by omega) (hf.mul hv)
        (by rw [mul_comm]; exact hdeep.mul v) (hm.mul (longitudinal t u))
    · exact .atom (Nat.succ_le_succ hk) (hf.mul ht.1)
        (by rw [mul_comm]; exact ht.2.product hdeep) (hm.mul (transverse_mode t i j))

theorem expand_relative (t : Fin 7) (hf : Relative 4 d f) : Expanded t d f := by
  induction hf with
  | const a => exact .atom le_rfl (.const _) (.base _) (by simp [Mode])
  | zero => exact .atom (Nat.zero_le _) (.zero _) (.base _) (.zero _ _)
  | add _ _ a b => exact a.add b
  | step i j _ h => exact h.step i j

end
end FQHEResearch.StaticD05.Four
