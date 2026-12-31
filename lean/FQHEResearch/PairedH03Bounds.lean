import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Paper V. Clear denominators by writing d = 2u, with d + m even. -/
namespace FQHEResearch.PairedH03

def cutoff (R : ℕ) := 1 + Nat.sqrt (1 + 4*R)
def Large (m R : ℕ) := 4*R + 2 + 5*cutoff R < m

/-- The neutral exponent in (V.3). -/
def neutral (d : ℤ) := ((d*d - 2*d + d%2) / 4).toNat

theorem neutral_four (d : ℤ) :
    4*(neutral d : ℤ) = d*d - 2*d + d%2 := by
  have h : d = 2*(d/2) + d%2 := by omega
  have he : d*d - 2*d + d%2 = 4*((d/2)*(d/2 - 1 + d%2)) := by
    have hr : d%2 = 0 ∨ d%2 = 1 := by omega
    rcases hr with hr|hr <;> rw [hr] at h ⊢ <;> nlinarith [congrArg (fun x : ℤ => x*x) h]
  have hn : 0 ≤ d*d - 2*d + d%2 := by
    rcases le_or_gt d 0 with ha|ha
    · nlinarith [sq_nonneg d, Int.emod_nonneg d (by decide : (2:ℤ) ≠ 0)]
    rcases le_or_gt 2 d with hb|hb
    · nlinarith [Int.emod_nonneg d (by decide : (2:ℤ) ≠ 0)]
    norm_num [show d = 1 by omega]
  unfold neutral
  omega

theorem neutral_reflect (d : ℤ) : neutral (2-d) = neutral d := by
  have h := neutral_four d
  have k := neutral_four (2-d)
  have e : (2-d)%2 = d%2 := by omega
  rw [e] at k
  have : (neutral (2-d) : ℤ) = neutral d := by linarith
  omega

def markedCost (l v : ℕ) := neutral ((l:ℤ)-v) + l*v

theorem marked_four (l v : ℕ) :
    4*(markedCost l v : ℤ) =
      ((l:ℤ)+v)^2 + 2*(v-l) + ((l:ℤ)-v)%2 := by
  unfold markedCost
  push_cast
  linarith [neutral_four ((l:ℤ)-v)]

theorem marked_small {l v R : ℕ} (h : markedCost l v ≤ R) : l+v ≤ cutoff R := by
  by_contra hn
  unfold cutoff at hn
  have he : 1+4*R < (l+v-1)*(l+v-1) := Nat.sqrt_lt.mp (by omega)
  have hl : (↑(l+v-1 : ℕ) : ℤ) = (l:ℤ) + v - 1 := by omega
  have he' : (1:ℤ)+4*R < (↑(l+v-1 : ℕ) : ℤ)*(↑(l+v-1 : ℕ) : ℤ) := by exact_mod_cast he
  rw [hl] at he'
  have h' : (markedCost l v : ℤ) ≤ R := by exact_mod_cast h
  linarith [marked_four l v, Int.emod_nonneg ((l:ℤ)-v) (by decide : (2:ℤ) ≠ 0),
    Int.ofNat_nonneg v]

theorem neutral_small {d : ℤ} {R : ℕ} (h : neutral d ≤ R) : d.natAbs ≤ cutoff R := by
  have he := marked_small (l := d.toNat) (v := (-d).toNat) (R := R)
  rw [markedCost, show (d.toNat : ℤ) - (-d).toNat = d by omega,
    show d.toNat * (-d).toNat = 0 by rw [mul_eq_zero]; omega, add_zero] at he
  specialize he h
  omega

theorem choose_two (a : ℕ) : 2*(a.choose 2 : ℤ) = (a:ℤ)*a-a := by
  have h := Nat.descFactorial_eq_factorial_mul_choose a 2
  simp only [Nat.descFactorial, Nat.factorial, Nat.sub_zero] at h
  cases a with
  | zero => simp
  | succ a =>
    simp only [Nat.succ_sub_one, mul_one, Nat.reduceMul] at h
    have e : (a:ℤ)*(a+1) = 2*((a+1).choose 2 : ℤ) := by exact_mod_cast h
    push_cast
    linarith

end FQHEResearch.PairedH03
