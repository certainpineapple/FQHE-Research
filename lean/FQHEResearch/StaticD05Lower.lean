import FQHEResearch.StaticD05Covariance

/-! An internal derivative lowers transverse order and commutes
with the cut projection when both degree indices are shifted. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

variable {d : ℕ} {f : P 4} {t : Fin 7} {e : Fin 6}

theorem diff_grade (e : Fin 6) (hf : Relative 4 d f) : Relative 4 (d-1) (diff e f) :=
  (derivative_grade hf _).1.sub (derivative_grade hf _).1

theorem fixed_vanish (hf : Relative 4 d f) (he : f = eigen 1 • shrink t f) : f = 0 := by
  have ex := expand_relative t hf
  clear hf
  have h (i : ℕ) : select t d i f = 0 := by
    have hm : select t d i (shrink t f) = eigen i • select t d i f := by
      clear he
      induction ex with
      | add _ _ a b => rw [map_add,map_add,map_add,a,b,smul_add]
      | @atom k g hk _ _ h =>
        rw [on_mode h,map_smul,select_mode i hk h]
        split_ifs with hi
        · rw [hi]
        · simp
    have ha := congrArg (select t d i) he
    rw [map_smul,hm,smul_smul] at ha
    have hn : eigen 1 * eigen i ≠ 1 := by
      have hi : eigen 1*eigen i = eigen (1+i) := by simp [eigen,pow_add]
      rw [hi,show (1 : ℂ) = eigen 0 by simp [eigen]]
      exact eigen_injective.ne (by omega)
    have hz : (eigen 1 * eigen i - 1) • select t d i f = 0 := by
      rw [sub_smul,one_smul,← ha,sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)
  have hs : slice t d d f = f := by
    clear he h
    induction ex with
    | add _ _ a b => rw [map_add,a,b]
    | atom hk _ _ hm => rw [slice_mode _ hk hm,if_pos hk]
  rw [← hs,slice,LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => h i

theorem diff_zero (he : Inside t e) (hf : Relative 4 d f) (hm : Mode t 0 f) :
    diff e f = 0 := by
  have h := diff_commute he (1/4) f
  rw [hm,pow_zero,Complex.ofReal_one,map_one,one_mul,C_mul'] at h
  exact fixed_vanish (t := t) (diff_grade e hf) (by simpa only [eigen,pow_one] using h)

theorem diff_slice (he : Inside t e) (hf : Relative 4 d f) (D : ℕ) :
    diff e (slice t d (D+1) f) = slice t (d-1) D (diff e f) := by
  have ex := expand_relative t hf
  clear hf
  induction ex with
  | add _ _ a b => simp only [map_add,a,b]
  | @atom k g hk h _ hm =>
    rw [slice_mode _ hk hm]
    cases k with
    | zero => rw [if_pos (Nat.zero_le _),diff_zero he h hm,map_zero]
    | succ k =>
      rw [slice_mode _ (by omega : k ≤ d-1) (hm.lower he)]
      simp only [Nat.succ_le_succ_iff]
      split_ifs <;> simp

theorem center_slice (he : Inside t e) (hf : Relative 4 d f) (D : ℕ) :
    center e (slice t d D f) = slice t d D (center e f) := by
  have ex := expand_relative t hf
  clear hf
  induction ex with
  | add _ _ a b => simp only [map_add,a,b]
  | atom hk _ _ hm =>
    rw [slice_mode _ hk hm,slice_mode _ hk (hm.centered he)]
    split_ifs <;> simp

end
end FQHEResearch.StaticD05.Four
