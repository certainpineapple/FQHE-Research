import FQHEResearch.JainK01Recurrence
import FQHEResearch.JainK01Exact

/-! Paper II, (A.4). The integer list recursion computes the
full signed coefficient, including all three permutation signs. -/

namespace FQHEResearch.JainK01Integer
open FQHEResearch.JainK01Tensor FQHEResearch.JainK01Expansion
open FQHEResearch.JainK01Laplace FQHEResearch.JainK01Recurrence
open FQHEResearch.JainK01Exact

noncomputable def castRow (F : Entry) (r : ℕ) : MatrixRow := fun b x => (F r b x : ℂ)

theorem contract_eq (F : Entry) (xs R A B : List ℕ) :
    (contract F xs R A B : ℂ) =
      triple (castRow F ∘ select R xs.length) (select A xs.length) (select B xs.length)
        (select xs xs.length) := by
  induction xs generalizing R A B with
  | nil => rw [List.length_nil,triple_empty,contract,Int.cast_one]
  | cons x xs ih =>
    rw [List.length_cons,triple_succ,contract,minor]
    simp only [sumTo_eq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun h _ => ?_
    have hz : select (x::xs) (xs.length+1) 0 = x := rfl
    rw [hz,select_tail]
    simp only [omitAt,← Function.comp_assoc]
    rw [Function.comp_assoc,← select_erase,← select_erase,← select_erase]
    simp only [Function.comp_apply,castRow]
    change ((if F (get R i.val) (get A j.val + get B h.val) x = 0 then 0
      else signed (i.val+j.val+h.val) (F (get R i.val) (get A j.val + get B h.val) x) *
        contract F xs (R.eraseIdx i.val) (A.eraseIdx j.val) (B.eraseIdx h.val) : ℤ) : ℂ) = _
    split
    next he =>
      simp only [select,he,Int.cast_zero,mul_zero,zero_mul]
    next =>
      rw [Int.cast_mul,signed_eq,ih]
      rfl

end FQHEResearch.JainK01Integer
