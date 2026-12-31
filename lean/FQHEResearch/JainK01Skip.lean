import FQHEResearch.JainK01Numbers

/-! Appendix C, nine-body boundary check. Skip whole zero summation
ranges using upper bounds on the surviving Vandermonde powers. -/

namespace FQHEResearch.JainK01Skip
open FQHEResearch.JainK01Exact FQHEResearch.JainK01Numbers

def top : List ℕ → ℕ
  | [] => 0
  | a::s => max a (top s)

theorem get_le (s : List ℕ) (i : ℕ) : get s i ≤ top s := by
  induction s generalizing i with
  | nil => simp [JainK01Exact.get,top]
  | cons a s ih =>
    cases i with
    | zero => exact le_max_left _ _
    | succ i => exact le_trans (ih i) (le_max_right _ _)

def test (z x b : ℕ) : Prop := x+z%3 ≤ z/3+b
instance (z x b : ℕ) : Decidable (test z x b) := inferInstanceAs (Decidable (x+z%3 ≤ z/3+b))

abbrev Rest := List ℕ → List ℕ → List ℕ → ℤ

def skip (x m : ℕ) (tail : Rest) (R A B : List ℕ) : ℤ :=
  sumTo (fun i =>
    let z := get R i
    if test z x (top A+top B) then
      sumTo (fun j =>
        if test z x (get A j+top B) then
          sumTo (fun h =>
            let c := ordinaryZ z (get A j + get B h) x
            if c = 0 then 0 else signed (i+j+h) c *
              tail (R.eraseIdx i) (A.eraseIdx j) (B.eraseIdx h)) m
        else 0) m
    else 0) m

theorem sum_congr (m : ℕ) {f g : ℕ → ℤ} (h : ∀ i, f i = g i) :
    sumTo f m = sumTo g m := congrArg (fun u => sumTo u m) (funext h)

theorem sum_zero (m : ℕ) {f : ℕ → ℤ} (h : ∀ i, f i = 0) : sumTo f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumTo,h,ih,add_zero]

theorem skip_eq (x m : ℕ) (tail : Rest) (R A B : List ℕ) :
    skip x m tail R A B = minor ordinaryZ R A B x tail m := by
  unfold skip minor
  apply sum_congr
  intro i
  dsimp only
  split
  · apply sum_congr
    intro j
    split
    · rfl
    next h =>
      symm
      refine sum_zero m fun k => ?_
      have hz : ordinaryZ (get R i) (get A j + get B k) x = 0 := by
        unfold test at h
        exact if_neg (by have := get_le B k; omega)
      simp only [hz,if_true]
  next h =>
    symm
    refine sum_zero m fun j => sum_zero m fun k => ?_
    have hz : ordinaryZ (get R i) (get A j + get B k) x = 0 := by
      unfold test at h
      exact if_neg (by have := get_le A j; have := get_le B k; omega)
    simp only [hz,if_true]

end FQHEResearch.JainK01Skip
