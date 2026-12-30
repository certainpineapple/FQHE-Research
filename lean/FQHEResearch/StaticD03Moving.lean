import FQHEResearch.StaticD03Diagonal

/-! Cancellation of the large change-of-chart factor against the
power of N from the radial measure. Exactly one monomial of a mixed
pair has to move to the opposite chart. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter Topology
noncomputable section

def opposite (q : Bool) (u : Product) := if q then u.right else u.left

def moving (q : Bool) (u : Product) (N : ℕ) : Product :=
  if q then ⟨u.left,turn N u.right⟩ else ⟨turn N u.left,u.right⟩

def loss (u : Product) (k h : ℕ) := sizeOfPower u.left + sizeOfPower u.right + k + h + 4

theorem moving_size (q : Bool) (u : Product) (k h : ℕ) (i : Split k h) (N : ℕ) :
    let a := sizeOfPower (profileJet k h (moving q u N) i)
    let b := sizeOfPower (turn N (opposite q u))
    N-loss u k h ≤ a ∧ a ≤ N+loss u k h ∧ a ≤ b+loss u k h := by
  have := i.1.isLt
  have := i.2.isLt
  cases q <;> simp only [sizeOfPower, profileJet, exponent, moving, opposite, turn,
    loss, if_true, Bool.false_eq_true, if_false] <;> omega

theorem moving_tame (q : Bool) (u : Product) (k h : ℕ) (i : Split k h) :
    Tame fun N => pieceJet N k h (moving q u N) i := by
  apply jet_tame
  all_goals cases q <;> simp only [moving, turn, Bool.false_eq_true, if_true, if_false]
  all_goals first | exact Controlled.const _ |
    exact (Controlled.shift 1).below fun _ => Nat.sub_le _ _

theorem adjusted_power (u : Powers) (a : ℕ → ℕ) (k : ℕ)
    (h : ∀ N, a N ≤ sizeOfPower (turn N u) + k) :
    Tame fun N => changeScale N u * changeScale N u * (N:ℝ)^a N := by
  refine ⟨sizeOfPower u+k,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  change |((Real.sqrt n)^sizeOfPower u / (Real.sqrt n)^sizeOfPower (turn n u)) *
    ((Real.sqrt n)^sizeOfPower u / (Real.sqrt n)^sizeOfPower (turn n u)) *
    (n:ℝ)^a n| ≤ _
  rw [← sq, div_pow, pow_right_comm _ (sizeOfPower u) 2,
    pow_right_comm _ (sizeOfPower (turn n u)) 2, Real.sq_sqrt hn'.le,
    abs_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ h₁ (by have := h n; omega)

theorem moving_decay (q : Bool) (u : Product) (k h : ℕ) (i : Split k h) :
    let f := fun N => changeScale N (opposite q u) * pieceJet N k h (moving q u N) i
    let v := fun N => profileJet k h (moving q u N) i
    Tendsto (fun N => f N * f N * measure N (v N) (v N)) atTop (𝓝 0) := by
  intro f v
  apply diagonal_decay v f (loss u k h)
  · exact Eventually.of_forall fun N =>
      ⟨(moving_size q u k h i N).1, (moving_size q u k h i N).2.1⟩
  · have ht := moving_tame q u k h i
    have hp := adjusted_power (opposite q u) (fun N => sizeOfPower (v N)) (loss u k h)
      (fun N => (moving_size q u k h i N).2.2)
    refine (hp.mul (ht.mul ht)).of_le (Eventually.of_forall fun N => le_of_eq ?_)
    unfold f
    congr 1
    ring

end
end FQHEResearch.StaticD03.Sphere