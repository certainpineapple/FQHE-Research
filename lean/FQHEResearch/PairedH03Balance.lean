import FQHEResearch.PairedH03Bounds
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Paper V, (R.4)–(R.6). The exceptional equation is over ℂ. -/
namespace FQHEResearch.PairedH03

theorem split_double {t a b : ℂ} (ht : t ≠ 0)
    (h : 4*(3*t-2)*a + (2-t)*b = 0) (hs : a-b/4 = 0) : a = 0 ∧ b = 0 := by
  have hb : t*b = 0 := by
    linear_combination h / 2 - 2*(3*t-2)*hs
  have h₀ := (mul_eq_zero.mp hb).resolve_left ht
  exact ⟨by simpa [h₀] using hs,h₀⟩

def degree (m : ℕ) : ℤ := (3*(m:ℤ)*(m-2)-m%2)/4

theorem degree_four (m : ℕ) : 4*degree m = 3*(m:ℤ)*(m-2)-m%2 := by
  have h := neutral_four (m:ℤ)
  have : 3*(m:ℤ)*(m-2)-m%2 = 4*(3*(neutral m : ℤ)-m%2) := by linarith
  unfold degree
  omega

def pairCost (a s : ℕ) := 6*a.choose 2 + 2*a*s + 2*s.choose 2

/-- Total relative degree of the two groups in (R.17). -/
theorem paired_degree {m a c : ℕ} (h : a+c=m) :
    (6*(a.choose 2 : ℤ) + 2*(c.choose 2 : ℤ)) =
      degree m + neutral (4*a-(m:ℤ)) := by
  subst m
  have hp : (4*(a:ℤ)-↑(a+c : ℕ))%2 = (↑(a+c : ℕ) : ℤ)%2 := by omega
  have h₁ := neutral_four (4*a-(↑(a+c : ℕ) : ℤ))
  rw [hp] at h₁
  have h₂ := degree_four (a+c)
  push_cast at *
  linarith [choose_two a, choose_two c]

/-- Extra degree on the leading marked specialization. -/
def extra (χ A l b v : ℕ) :=
  (l+2*b)*(A+l+b-1) + b*A + v*(A+l) - (1-χ)*b*(b-1+l)

def offset (χ A l b v : ℕ) := markedCost l v + b*A + χ*b*(b-1+l)

theorem cost_eq {χ : ℕ} (hc : χ ≤ 1) (A l b v : ℕ) :
    (pairCost (A+l+b) (l+2*b+v) : ℤ) + extra χ A l b v =
      degree (2*A+3*l+4*b+v) + offset χ A l b v := by
  have hn : (l+2*b)*(A+l+b-1) = (l+2*b)*(A+l+b) - (l+2*b) := by
    rw [Nat.mul_sub, Nat.mul_one]
  have h₁ : b*(b-1+l) + b = b*(b+l) := by
    rw [Nat.mul_add, Nat.mul_add, add_right_comm, Nat.mul_sub, Nat.mul_one,
      Nat.sub_add_cancel (by nlinarith)]
  have h₂ : (l+2*b)*(A+l+b-1) + (l+2*b) = (l+2*b)*(A+l+b) := by
    rw [hn, Nat.sub_add_cancel]
    by_cases h : A+l+b=0
    · simp [show l = 0 by omega,show b = 0 by omega]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hu : (1-χ)*b*(b-1+l) ≤ (l+2*b)*(A+l+b-1) + b*A + v*(A+l) := by
    apply le_trans _ (Nat.le_add_right _ _)
    apply le_trans _ (Nat.le_add_right _ _)
    rw [Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_right _ (show 1-χ ≤ 1 by omega))
    rw [one_mul]
    by_cases hb : b = 0
    · simp [hb]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₃ := degree_four (2*A+3*l+4*b+v)
  have h₄ := choose_two (A+l+b)
  have h₅ := choose_two (l+2*b+v)
  unfold pairCost extra offset
  rw [Nat.cast_sub hu]
  have h₆ : ((b:ℤ)*↑(b-1+l : ℕ)) + b = b*((b:ℤ)+l) := by exact_mod_cast h₁
  have h₇ : ((l:ℤ)+2*b)*↑(A+l+b-1 : ℕ) + (l+2*b) = (l+2*b)*((A:ℤ)+l+b) := by
    exact_mod_cast h₂
  push_cast [Nat.cast_sub hc] at *
  have h₈ : (2*(A:ℤ)+3*l+4*b+v)%2 = ((l:ℤ)-v)%2 := by omega
  linarith [marked_four l v]

end FQHEResearch.PairedH03
