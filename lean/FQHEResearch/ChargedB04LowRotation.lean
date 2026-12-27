import FQHEResearch.ChargedB04LowSpan

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

theorem rotate_up_mult (P m j : ℕ) :
    rotate .up P m (mult j) = (j:ℂ) • mult (j-1) := by
  simp [rotate,mult,smul_eq_C_mul,derivative_X_pow]

theorem rotate_down_mult (P m j : ℕ) :
    rotate .down P m (mult j) = ((m:ℂ)-j) • mult (j+1) := by
  simp only [rotate,mult,orbit_down_X,Prod.smul_fst,Prod.smul_snd,smul_eq_C_mul]
  simp [orbit,smul_eq_C_mul]

theorem rotate_up_diff (P m j : ℕ) :
    rotate .up P m (diff j) = (j:ℂ) • diff (j-1) := by
  simp [rotate,diff,smul_eq_C_mul,derivative_X_pow]

theorem rotate_down_diff (P m j : ℕ) :
    rotate .down P m (diff j) = (((m+2:ℕ):ℂ)-j) • diff (j+1) - (P:ℂ) • mult j := by
  simp only [rotate,mult,diff,orbit_down_X,smul_eq_C_mul]
  simp [orbit,smul_eq_C_mul]

theorem rotate_down_last_diff (P m : ℕ) :
    rotate .down P m (diff (m+1)) = boundary P m := by
  rw [rotate_down_diff,show ((m+2:ℕ):ℂ)-((m+1:ℕ):ℂ)=1 by push_cast;ring]
  simp [boundary,mult,diff,smul_eq_C_mul]

theorem rotate_up_boundary (P m : ℕ) :
    rotate .up P m (boundary P m) =
      ((m+2:ℕ):ℂ) • diff (m+1) - ((P:ℂ)*((m+1:ℕ):ℂ)) • mult m := by
  simp [rotate,boundary,diff,mult,smul_eq_C_mul,derivative_mul,derivative_X_pow,map_ofNat]
  constructor <;> ring

theorem rotate_down_boundary (P m : ℕ) :
    rotate .down P m (boundary P m) = 0 := by
  simp only [rotate,boundary,orbit_down_X,sub_self,map_zero,zero_mul]
  simp only [orbit,derivative_mul,map_neg,derivative_C,derivative_X_pow,Nat.succ_sub_one,
    map_zero,zero_mul,mul_zero,zero_add,add_zero,sub_zero,neg_zero,Prod.mk_eq_zero,
    map_natCast,map_add,map_one,derivative_natCast,Nat.cast_succ]
  constructor
  · ring
  · simp

/-- Rotation of a filled lower-shell row is a linear combination of
other filled rows, hence vanishes in its original determinant slot. -/
theorem low_rotate {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a : Axis) (P m : ℕ) (ℓ : Row →ₗ[ℂ] M) (i : Low m)
    (h : ∀ j : Low m, j≠i → ℓ (low P m j)=0) :
    ℓ (rotate a P m (low P m i))=0 := by
  have hdiff (j : ℕ) (hj : j<m+2) (he : Sum.inl (⟨j,hj⟩ : Fin (m+2)) ≠ i) :
      ℓ (diff j) = 0 := h _ he
  have hmult (j : ℕ) (hj : j<m+1) (he : Sum.inr (⟨j,hj⟩ : Fin (m+1)).castSucc ≠ i) :
      ℓ (mult j) = 0 := by
    simpa only [low_mult] using h _ he
  cases i with
  | inl j =>
    rw [low_diff]
    cases a with
    | up =>
      rw [rotate_up_diff,map_smul]
      by_cases hj : j.val=0
      · simp [hj]
      · rw [hdiff _ (by omega) (by intro he; have := congrArg Fin.val (Sum.inl.inj he); simp at this; omega),
          smul_zero]
    | down =>
      by_cases hj : j.val=m+1
      · rw [hj,rotate_down_last_diff,←low_last]
        exact h _ (by simp)
      · rw [rotate_down_diff,map_sub,map_smul,map_smul,
          hdiff _ (by omega) (by intro he; have := congrArg Fin.val (Sum.inl.inj he); simp at this),
          hmult _ (by omega) (by simp),smul_zero,smul_zero,sub_zero]
  | inr j =>
    revert h hdiff hmult
    refine Fin.lastCases ?_ (fun k=>?_) j
    · intro h hdiff hmult
      rw [low_last]
      cases a with
      | up =>
        rw [rotate_up_boundary,map_sub,map_smul,map_smul,
          hdiff _ (by omega) (by simp),hmult _ (by omega) (by intro h; have := congrArg Fin.val (Sum.inr.inj h); simp at this),smul_zero,smul_zero,sub_zero]
      | down => rw [rotate_down_boundary,map_zero]
    · intro h _ hmult
      rw [low_mult]
      cases a with
      | up =>
        rw [rotate_up_mult,map_smul]
        by_cases hk : k.val=0
        · simp [hk]
        · rw [hmult _ (by omega) (by intro he; have := congrArg Fin.val (Sum.inr.inj he); simp at this; omega),
            smul_zero]
      | down =>
        rw [rotate_down_mult,map_smul]
        by_cases hk : k.val=m
        · simp [hk]
        · rw [hmult _ (by omega) (by intro he; have := congrArg Fin.val (Sum.inr.inj he); simp at this),
            smul_zero]

end FQHEResearch.SingleQP
