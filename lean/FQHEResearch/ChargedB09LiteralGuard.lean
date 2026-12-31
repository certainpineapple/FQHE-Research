import FQHEResearch.ChargedB09ColumnConverse
import FQHEResearch.ChargedB09LiteralEntry

namespace FQHEResearch.ChargedB09

theorem literalTripleLabel_column_iff (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm)
    (e : Fin 8 → Fin 18) (i : Fin 8) (high : Bool)
    (hr : if high then 10 ≤ R (v.2.2 i) ∧ R (v.2.2 i) < 14+2*k
      else R (v.2.2 i) < 10) :
    literalTripleLabel k R v i ∈ labelledColumn k (e i).val high ↔
      literalRows k R (v.2.2 i) (Promotion.input (p:=2) (q:=7) (literalCopies v) i)
        (e i) ≠ 0 := by
  rw [labelledColumn_spec_iff,literalTripleLabel_entry]
  have hx := (v.1 i).isLt
  have hy := (v.2.1 i).isLt
  simp only [literalTripleLabel,hr,hx,hy,true_and,eq_self]
  split
  · rename_i hg
    simp only [hg,true_and,Int.cast_ne_zero]
  · rename_i hg
    simp only [hg,false_and,ne_eq,not_true_eq_false]

end FQHEResearch.ChargedB09
