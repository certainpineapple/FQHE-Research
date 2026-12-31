import FQHEResearch.ChargedB09Coordinates

/-! Increasing one electronic power. A forbidden step either collides
with the next particle or exceeds the physical flux. -/

namespace FQHEResearch.ChargedB09.Electronic
open JainA02RelativeIdeal JainA02FluxBasis JainA08Occupation

def tuple (a : ℕ → ℕ) (i : Fin 8) := a i.val

def inc (a : ℕ → ℕ) (i : Fin 8) :=
  Function.update (tuple a) i (a i + 1)

def limit (a : ℕ → ℕ) (i : ℕ) := if i == 7 then 18 else a (i+1)

variable {a : ℕ → ℕ}

theorem next (h : good a = true) (i : ℕ) (hi : i < 7) : a i < a (i+1) := by
  simp only [good,Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1 _ (List.mem_range.mpr hi))

theorem inc_strict (h : good a = true) (i : Fin 8) (hi : a i + 1 < limit a i) :
    StrictMono (inc a i) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  have hj := next h j j.isLt
  have h₁ : a (j.val+1) ≤ inc a i j.succ := by
    by_cases he : j.succ = i
    · subst i; simp [inc]
    · rw [inc,Function.update_of_ne he]; rfl
  apply lt_of_lt_of_le _ h₁
  by_cases he : j.castSucc = i
  · subst i
    simp only [inc,Function.update_self]
    rw [limit,if_neg (by simp; omega)] at hi
    exact hi
  · rw [inc,Function.update_of_ne he]; exact hj

theorem inc_zero {v : P 7} (hs : Statistics 2 v) (hf : v ∈ FluxSpace 7 17)
    (h : good a = true) (i : Fin 8) (hi : ¬ a i + 1 < limit a i) :
    atTuple v (inc a i) = 0 := by
  by_contra hn
  have hb := bounded hf hn i
  have he : inc a i i = a i + 1 := Function.update_self ..
  rw [he] at hb
  unfold limit at hi
  split at hi
  · omega
  · next hne =>
    have h₀ : i.val < 7 := by simp at hne; omega
    have h₁ := next h i h₀
    let j : Fin 8 := ⟨i.val+1,by omega⟩
    have hj : j ≠ i := by simp [j,Fin.ext_iff]
    have inj : Function.Injective (inc a i) := fermion_injective (by decide) (by decide) hs hn
    apply hj
    apply inj
    rw [he,inc,Function.update_of_ne hj]
    change a (i.val+1) = _
    omega

end FQHEResearch.ChargedB09.Electronic
