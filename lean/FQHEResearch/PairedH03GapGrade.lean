import FQHEResearch.PairedH03Edges

/-! The marked product is homogeneous of precisely the excess in (R.5).
The four groups may have size zero. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02GroupingShiftBridge

variable {k s : ℕ} {q : Shape} {u : Fin k → Labels q} {a : Fin s → Labels q}
  {T : RPoly k s}

open JainA06

def gapCost (q : Shape) (χ : ℕ) :=
  q.b.choose 2 * (2+2*χ) + q.l.choose 2 * 2 + q.b*q.l*(2+χ) +
    q.A*q.b*3 + q.A*q.l + q.A*q.v + q.l*q.v

theorem gap_sum (q : Shape) (χ : ℕ) :
    ∑ e : Gap q, gapPower χ e = gapCost q χ := by
  simp [Fintype.sum_sum_type,gapPower,gapCost,center_card]
  ring

theorem extra_grade (q : Shape) (χ : ℕ) :
    IsHomogeneous (extraFactor q χ) (gapCost q χ) := by
  rw [← gap_sum]
  apply IsHomogeneous.prod
  intro e _
  simpa only [one_mul] using
    ((isHomogeneous_X (R:=ℂ) (ends e).2).sub
      (isHomogeneous_X (R:=ℂ) (ends e).1)).pow (gapPower χ e)

theorem gap_balance (q : Shape) (χ : ℕ) :
    (pairDegree q.pairs q.singles : ℤ) + gapCost q χ = degree q.size + q.shift χ := by
  rcases q with ⟨A,l,b,v⟩
  have h₁ := degree_four (2*A+3*l+4*b+v)
  have h₂ := choose_two (A+l+b)
  have h₃ := choose_two (l+2*b+v)
  have h₄ := choose_two l
  have h₅ := choose_two b
  have hb : b*(b-1+l) + b = b*(b+l) := by
    rw [Nat.mul_add,Nat.mul_add,add_right_comm,Nat.mul_sub,Nat.mul_one,
      Nat.sub_add_cancel (by nlinarith)]
  have hz : (b:ℤ)*↑(b-1+l : ℕ) + b = b*((b:ℤ)+l) := by exact_mod_cast hb
  have hχ := congrArg (fun x : ℤ => χ*x) hz
  have hc := congrArg (fun x : ℤ => χ*x) h₅
  have hm : (2*(A:ℤ)+3*l+4*b+v)%2 = ((l:ℤ)-v)%2 := by omega
  simp only [Shape.pairs,Shape.size,Shape.singles,Shape.shift,pairDegree,gapCost,offset]
  push_cast at *
  linarith only [h₁,h₂,h₃,h₄,h₅,hχ,hc,hm,marked_four l v]

end FQHEResearch.PairedH03
