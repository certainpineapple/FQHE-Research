import FQHEResearch.ChargedB09GaugeAll
import FQHEResearch.ChargedB09LiteralCore

/-! Cast the exact integer X.22 commutators to the actual one-particle
physical operators. The extensions are zero at both degree boundaries. -/
namespace FQHEResearch.ChargedB09

noncomputable def extendOp (R : Operator) (t e : ℕ) : ℂ :=
  if ht : t < 15 then if he : e < 18 then R ⟨t,ht⟩ ⟨e,he⟩ else 0 else 0

theorem extend_orbital (l i t e : ℕ) :
    extendOp (orbital l i).op t e = (rowEntryZ l i t e : ℂ) := by
  unfold extendOp rowEntryZ
  by_cases ht : t < 15
  · rw [dif_pos ht]
    by_cases he : e < 18
    · rw [dif_pos he,orbital_entry]
      simp only [ht,he,true_and]
      by_cases hg : e+l=t+i <;> simp [hg]
    · rw [dif_neg he,if_neg (fun h => he h.2.1)]
      norm_num
  · rw [dif_neg ht,if_neg (fun h => ht h.1)]
    norm_num

/-- Raising differentiates the output and subtracts the derivative
on the input; its exact coefficient on each orbital is i. -/
theorem orbital_commUp (l i t e : ℕ) (hl : l ≤ 14)
    (hi : i < 4+2*l) (ht : t < 15) :
    ((e+1 : ℕ):ℂ)*extendOp (orbital l i).op t (e+1) -
      (t:ℂ)*extendOp (orbital l i).op (t-1) e =
      (i:ℂ)*extendOp (orbital l (i-1)).op t e := by
  simp only [extend_orbital]
  have he := congrArg (fun z : ℤ => (z:ℂ))
    (commUp_of_check (e:=e) (gauge_checked l hl) hi ht)
  simpa only [commUpZ,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using he

/-- Lowering with the actual degree-17 and degree-14 coefficients,
including the explicit zero boundary at the first output power. -/
theorem orbital_commDown (l i t e : ℕ) (hl : l ≤ 14)
    (hi : i < 4+2*l) (ht : t < 15) :
    ((18-e : ℕ):ℂ)*(if e=0 then 0 else extendOp (orbital l i).op t (e-1)) -
      ((14-t : ℕ):ℂ)*extendOp (orbital l i).op (t+1) e =
      ((3+2*l-i : ℕ):ℂ)*extendOp (orbital l (i+1)).op t e := by
  simp only [extend_orbital]
  have he := congrArg (fun z : ℤ => (z:ℂ))
    (commDown_of_check (e:=e) (gauge_checked l hl) hi ht)
  unfold commDownZ at he
  by_cases hz : e=0 <;> simpa only [hz,if_pos,if_neg,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_zero] using he

end FQHEResearch.ChargedB09
