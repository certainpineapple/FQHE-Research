import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Paper I, §11. Finite ordered compositions indexing the Euler
recurrence. The denominator is the product of the positive suffix
weights. Each term can therefore be used separately for positivity. -/

namespace FQHEResearch.JainA05RankStability.Exterior

def degreeWord (u : List ℕ+) := (u.map PNat.val).sum

def denominator : List ℕ+ → ℕ
  | [] => 1
  | j::u => degreeWord (j::u) * denominator u

theorem degreeWord_cons (j : ℕ+) (u : List ℕ+) :
    degreeWord (j::u) = j.val + degreeWord u := rfl

theorem denominator_pos (u : List ℕ+) : 0 < denominator u := by
  induction u with
  | nil => exact Nat.zero_lt_one
  | cons j u ih =>
    rw [denominator,degreeWord_cons]
    exact Nat.mul_pos (Nat.add_pos_left j.2 _) ih

def part (k : ℕ) : ℕ+ := ⟨k+1, Nat.succ_pos _⟩

def compositions : ℕ → Finset (List ℕ+)
  | 0 => {[]}
  | n+1 => (Finset.univ : Finset (Fin (n+1))).biUnion fun i =>
      (compositions (n-i.val)).image (List.cons (part i.val))
termination_by n => n
decreasing_by omega

theorem degreeWord_composition (n : ℕ) (u : List ℕ+) (h : u ∈ compositions n) :
    degreeWord u = n := by
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    cases n with
    | zero =>
      rw [compositions, Finset.mem_singleton] at h
      subst u
      rfl
    | succ n =>
      rw [compositions, Finset.mem_biUnion] at h
      obtain ⟨i,_,hi⟩ := h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
      rw [degreeWord_cons, ih _ (by omega : n-i.val < n+1) _ hv]
      change i.val+1 + (n-i.val) = n+1
      omega

theorem compositions_sum {E : Type*} [AddCommMonoid E] (n : ℕ) (F : List ℕ+ → E) :
    ∑ u ∈ compositions (n+1), F u =
      ∑ k ∈ Finset.range (n+1), ∑ u ∈ compositions (n-k), F (part k :: u) := by
  rw [compositions, Finset.sum_biUnion, ← Fin.sum_univ_eq_sum_range]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image]
    exact fun _ _ _ _ he => (List.cons.inj he).2
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hv
    have he' : j.val+1 = i.val+1 := congrArg PNat.val (List.cons.inj he).1
    exact hij (Fin.ext (by omega))

end FQHEResearch.JainA05RankStability.Exterior
