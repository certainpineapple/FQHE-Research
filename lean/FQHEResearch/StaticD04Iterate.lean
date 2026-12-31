import FQHEResearch.StaticD04Ladder

/-! Repeated annihilation. Its norm in degree d is bounded by a
falling factorial, also when the number of derivatives exceeds d. -/

namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped InnerProductSpace
noncomputable section

variable {s d : ℕ} {x : P s}

def fall (v : Axis s) (k : ℕ) : P s →ₗ[ℂ] P s := (lower v)^k

@[simp] theorem fall_zero (v : Axis s) (x : P s) : fall v 0 x = x := by simp [fall]

theorem fall_succ (v : Axis s) (k : ℕ) (x : P s) :
    fall v (k+1) x = lower v (fall v k x) := by rw [fall, pow_succ', fall]; rfl

theorem fall_first (v : Axis s) (k : ℕ) (x : P s) :
    fall v (k+1) x = fall v k (lower v x) := by rw [fall, pow_succ, fall]; rfl

theorem fall_grade (v : Axis s) (k : ℕ) (hx : x.IsHomogeneous d) :
    (fall v k x).IsHomogeneous (d-k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [fall_succ,← Nat.sub_sub]
    exact lower_grade v ih

theorem fall_comm (u v : Axis s) (k : ℕ) (x : P s) :
    lower u (fall v k x) = fall v k (lower u x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [fall_succ,lower_comm,ih,fall_succ]

theorem fall_adjoint (v : Axis s) (k : ℕ) (x y : P s) :
    ⟪linear v ^ k * x,y⟫_ℂ = ⟪x,fall v k y⟫_ℂ := by
  induction k generalizing y with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_assoc,inner_linear,ih,fall_first]

theorem dot_pos (v : Axis s) : 0 ≤ dot v v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem fall_norm (v : Axis s) (k : ℕ) (hx : x.IsHomogeneous d) :
    ‖fall v k x‖^2 ≤ dot v v ^ k * d.descFactorial k * ‖x‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fall_succ, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    refine (lower_bound (fall_grade v k hx) v).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))
      (dot_pos v)).trans_eq ?_
    ring

theorem fall_sub (v u : Axis s) (c : ℝ) (k : ℕ) (hx : lower u x = 0) :
    fall (v-c • u) k x = fall v k x := by
  induction k with
  | zero => simp
  | succ k ih => rw [fall_succ,ih,lower_sub,fall_comm u v,hx,map_zero,smul_zero,sub_zero,fall_succ]

theorem fall_power (v u : Axis s) (k n : ℕ) :
    fall v k (linear u ^ n) =
      ((n.descFactorial k:ℂ) * (dot v u:ℂ)^k) • linear u ^ (n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [fall_succ,ih,map_smul,lower_pow,lower_linear,Nat.descFactorial_succ,
      Nat.cast_mul,pow_succ,← Nat.sub_sub,← C_mul',← C_mul']
    simp only [map_mul]
    ring

end
end FQHEResearch.StaticD04
