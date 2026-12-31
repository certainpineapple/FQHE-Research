import FQHEResearch.ChargedB09Reduce
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Equal-key collection is valid over any coefficient ring. In
particular the computational grouping entails no modular reduction. -/

namespace FQHEResearch.ChargedB09

variable {K : Type*} [CommRing K]

def pairing (x : ℕ → K) : List Term → K
  | [] => 0
  | t :: ts => (t.2 : K) * x t.1 + pairing x ts

@[simp] theorem pairing_append (x : ℕ → K) (a b : List Term) :
    pairing x (a ++ b) = pairing x a + pairing x b := by
  induction a with
  | nil => simp [pairing]
  | cons t ts ih => simp [pairing, ih, add_assoc]

theorem pairing_mergeAux (x : ℕ → K) (n : ℕ) (a b : List Term) :
    pairing x (mergeAux n a b) = pairing x a + pairing x b := by
  induction n generalizing a b with
  | zero => exact pairing_append x a b
  | succ n ih =>
    cases a with
    | nil => simp [mergeAux, pairing]
    | cons a as =>
      cases b with
      | nil => simp [mergeAux, pairing]
      | cons b bs =>
        rw [mergeAux]
        split
        · simp only [pairing, ih, add_assoc]
        split
        · rw [pairing, ih, add_left_comm]
          rfl
        next h1 h2 =>
          have hab : a.1 = b.1 := by omega
          split
          · next hz =>
            have he : (a.2 : K) * x b.1 + (b.2 : K) * x b.1 = 0 := by
              rw [← add_mul, ← Int.cast_add, eq_of_beq hz, Int.cast_zero, zero_mul]
            rw [ih, pairing, pairing, hab, add_add_add_comm, he, zero_add]
          · simp only [pairing, ih, hab, Int.cast_add, add_mul]
            rw [add_add_add_comm]

theorem pairing_merge (x : ℕ → K) (a b : List Term) :
    pairing x (merge a b) = pairing x a + pairing x b :=
  pairing_mergeAux x _ _ _

theorem pairing_pairwise (x : ℕ → K) (a : List (List Term)) :
    pairing x (pairwise a).flatten = pairing x a.flatten := by
  match a with
  | [] | [_] => rfl
  | a :: b :: t => simp [pairwise, pairing_merge, pairing_pairwise x t, add_assoc]

theorem pairing_reduce (x : ℕ → K) (n : ℕ) (t : List (List Term)) :
    pairing x (reduce n t) = pairing x t.flatten := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [reduce, ih, pairing_pairwise]

theorem pairing_combine (x : ℕ → K) (t : List Term) :
    pairing x (combine t) = pairing x t := by
  rw [combine, pairing_reduce]
  induction t with
  | nil => rfl
  | cons a l ih => simpa only [List.map_cons,List.flatten_cons,List.singleton_append,pairing]
      using congrArg ((a.2 : K) * x a.1 + ·) ih

end FQHEResearch.ChargedB09
