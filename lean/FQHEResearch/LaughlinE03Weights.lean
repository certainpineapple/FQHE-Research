import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Nat

/-! Encoding a row displacement by a single power. Earlier small parts
dominate every later part, which will isolate a determinant term. -/

namespace FQHEResearch.LaughlinE03

def weight (n d l : ℕ) := (n+1)^d - (n+1)^(d-l)

def code {n : ℕ} (d : ℕ) (u : Fin n → ℕ) := ∑ i, weight n d (u i)

theorem weight_zero (n d : ℕ) : weight n d 0 = 0 := by simp [weight]

variable {n d : ℕ} {u v : Fin n → ℕ}

theorem code_perm (d : ℕ) (u : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    code d (u ∘ σ) = code d u := Equiv.sum_comp σ (fun i => weight n d (u i))

private theorem weight_le (n d a : ℕ) :
    weight n d a + (n+1)^(d-a) = (n+1)^d := by
  rw [weight, Nat.sub_add_cancel (Nat.pow_le_pow_right (by omega) (by omega))]

theorem code_drop (hu : Monotone u) (hb : ∀ i, u i ≤ d) (i j : Fin n) (hij : i ≤ j)
    (hp : ∀ l < i, v l = u l) (hj : v j < u i) : code d v < code d u := by
  let w := (n+1)^(d-u i)
  have hw : 0 < w := Nat.pow_pos (Nat.succ_pos _)
  have ha (l : Fin n) :
      weight n d (v l) + (if l = j then (n+1)*w else 0) ≤ weight n d (u l) + w := by
    by_cases hl : l < i
    · rw [hp _ hl, if_neg (ne_of_lt (hl.trans_le hij))]
      omega
    have hu' := hu (le_of_not_gt hl)
    have h₁ : (n+1)^d ≤ weight n d (u l) + w := by
      have he : (n+1)^(d-u l) ≤ w := Nat.pow_le_pow_right (by omega) (by omega)
      exact (weight_le n d (u l)).symm.le.trans (Nat.add_le_add_left he _)
    apply le_trans _ h₁
    split
    · subst l
      have ht : (n+1)*w ≤ (n+1)^(d-v j) := by
        rw [Nat.mul_comm, show w * (n+1) = (n+1)^(d-u i+1) from (pow_succ _ _).symm]
        exact Nat.pow_le_pow_right (by omega) (by have := hb i; omega)
      exact (Nat.add_le_add_left ht _).trans (weight_le n d (v j)).le
    · simp [weight]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun l _ => ha l)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, Fintype.sum_ite_eq' j (fun _ => (n+1)*w), Nat.succ_mul] at ht
  unfold code
  omega

/-- A displaced row cannot take the first changed column if its code
did not decrease and the earlier rows are already in position. -/
theorem code_rigid (hu : Monotone u) (hb : ∀ i, u i ≤ d) (hc : code d u ≤ code d v)
    (j : Fin n) (hp : ∀ l, l.val + u l < j.val + v j → v l = u l) :
    v j = u j := by
  by_contra h
  have hj : v j < u j := by
    by_contra hn
    exact h (hp j (by omega))
  let T := Finset.univ.filter (fun l => j.val + v j ≤ l.val + u l)
  have ht : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  let i := T.min' ⟨j,ht⟩
  have hi : i ≤ j := Finset.min'_le T _ ht
  have he : j.val + v j ≤ i.val + u i := (Finset.mem_filter.mp (T.min'_mem _)).2
  have hw (l) (hl : l < i) : v l = u l := by
    apply hp l
    exact lt_of_not_ge (fun he => not_le_of_gt hl (Finset.min'_le T _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)))
  have hh : v j < u i := by
    rcases hi.lt_or_eq with hlt|heq
    · omega
    · rw [heq]; exact hj
  exact not_le_of_gt (code_drop hu hb i j hi hw hh) hc

end FQHEResearch.LaughlinE03