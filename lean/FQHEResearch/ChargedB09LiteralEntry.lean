import FQHEResearch.ChargedB09LabelledMinor
import FQHEResearch.ChargedB09LiteralCore

namespace FQHEResearch.ChargedB09

/-- The label of a physical permutation term, before the guard drops
the vanishing local entries. -/
def literalTripleLabel (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm) (i : Fin 8) :
    TripleLabel :=
  ⟨(v.1 i).val,(v.2.1 i).val,R (v.2.2 i),
    coeff (level k (R (v.2.2 i))) (orbit (R (v.2.2 i)))
      ((v.1 i).val+(v.2.1 i).val)⟩

def literalCopies (v : ThreePerm) : chargedPowerCopies 2 8 :=
  fun f => if f = 0 then v.1 else v.2.1

theorem literalCopies_input (v : ThreePerm) (i : Fin 8) :
    (Promotion.input (p:=2) (q:=7) (literalCopies v) i).val =
      (v.1 i).val+(v.2.1 i).val := by
  change chargedPowerInputExponent (literalCopies v) i = _
  simp [chargedPowerInputExponent,Fin.sum_univ_two,literalCopies]

/-- Exact physical orbital entry, with the same grade and same
integer coefficient as the sparse label; the false grade is zero. -/
theorem literalTripleLabel_entry (k : ℕ) (R : Fin 8 → ℕ) (v : ThreePerm)
    (e : Fin 8 → Fin 18) (i : Fin 8) :
    literalRows k R (v.2.2 i) (Promotion.input (p:=2) (q:=7) (literalCopies v) i)
      (e i) =
    if (literalTripleLabel k R v i).x+(literalTripleLabel k R v i).y+
        orbit (literalTripleLabel k R v i).row =
      (e i).val+level k (literalTripleLabel k R v i).row then
      ((literalTripleLabel k R v i).value : ℂ) else 0 := by
  unfold literalRows literalTripleLabel
  rw [orbital_entry,literalCopies_input]
  by_cases h : (e i).val + level k (R (v.2.2 i)) =
      (v.1 i).val + (v.2.1 i).val + orbit (R (v.2.2 i))
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

end FQHEResearch.ChargedB09
