import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Paper II, (A.4). Integer recurrence on the ordered surviving
row lists. Zero entries are skipped before forming a smaller minor. -/

namespace FQHEResearch.JainK01Exact

abbrev Entry := ℕ → ℕ → ℕ → ℤ

def get (s : List ℕ) (i : ℕ) := s[i]?.getD 0

def select (s : List ℕ) (m : ℕ) : Fin m → ℕ := fun i => get s i.val

def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m+1 => sumTo f m + f m

def signed (i : ℕ) (a : ℤ) := if i % 2 = 0 then a else -a

def minor (F : Entry) (R A B : List ℕ) (x : ℕ)
    (tail : List ℕ → List ℕ → List ℕ → ℤ) (m : ℕ) :=
  sumTo (fun i => sumTo (fun j => sumTo (fun h =>
    let c := F (get R i) (get A j + get B h) x
    if c = 0 then 0 else signed (i+j+h) c *
      tail (R.eraseIdx i) (A.eraseIdx j) (B.eraseIdx h)) m) m) m

def contract (F : Entry) : List ℕ → List ℕ → List ℕ → List ℕ → ℤ
  | [], _, _, _ => 1
  | x::xs, R, A, B => minor F R A B x (contract F xs) (xs.length+1)

theorem sumTo_eq (m : ℕ) (f : ℕ → ℤ) :
    (sumTo f m : ℂ) = ∑ i : Fin m, (f i.val : ℂ) := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    rw [sumTo,Int.cast_add,ih,Fin.sum_univ_castSucc]
    rfl

theorem signed_eq (i : ℕ) (a : ℤ) :
    (signed i a : ℂ) = (-1 : ℂ)^i * (a : ℂ) := by
  have he : i = 2*(i/2)+i%2 := by omega
  conv_rhs => rw [he,pow_add,pow_mul]
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with h|h <;> simp [signed,h]

theorem select_erase (s : List ℕ) {m : ℕ} (i : Fin (m+1)) :
    select (s.eraseIdx i.val) m = select s (m+1) ∘ i.succAbove := by
  funext j
  by_cases h : j.val < i.val
  · simp [select,get,List.getElem?_eraseIdx_of_lt h,
      Fin.succAbove_of_castSucc_lt i j (by exact h)]
  · simp [select,get,List.getElem?_eraseIdx_of_ge (le_of_not_gt h),
      Fin.succAbove_of_le_castSucc i j (by exact le_of_not_gt h)]

theorem select_tail (x : ℕ) (xs : List ℕ) (m : ℕ) :
    select (x::xs) (m+1) ∘ Fin.succ = select xs m := by
  funext j
  simp [select,get]

end FQHEResearch.JainK01Exact
