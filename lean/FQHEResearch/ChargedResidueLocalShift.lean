import FQHEResearch.ChargedLiftRow
import FQHEResearch.ChargedWeightedPoles
import Mathlib.Tactic.NormNum

namespace FQHEResearch
open MvPolynomial

noncomputable def chargedClearedMixed {q : ℕ} (i j : Fin (q+1))
    (W N H : MvPolynomial (Fin (q+1)) ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  W*(-C (1/2 : ℂ)*chargedPartial i H+chargedPartial j H)+N*H

theorem chargedPartial_sub_center {q : ℕ} (i j : Fin (q+1)) (w : ℂ) :
    chargedPartial i (X j-C w : MvPolynomial (Fin (q+1)) ℂ) =
      if j=i then 1 else 0 := by
  simp [chargedPartial_sub,chargedPartial_C,chargedPartial_X]

theorem chargedMixed_cross_collapse {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (w : ℂ) (W N H : MvPolynomial (Fin (q+1)) ℂ) :
    rename (chargedCollapse i j)
      (chargedClearedMixed i j W N ((X i-C w)*(X j-C w)^2*H)) =
      (X i-C w)^3*rename (chargedCollapse i j) (chargedClearedMixed i j W N H) +
      C (3/2 : ℂ)*(X i-C w)^2*rename (chargedCollapse i j) W*
        rename (chargedCollapse i j) H := by
  classical
  simp only [chargedClearedMixed,pow_two,chargedPartial_mul,chargedPartial_sub_center,
    if_pos rfl,if_neg hne,if_neg (Ne.symm hne),zero_mul,mul_zero,zero_add,add_zero,
    one_mul,mul_one,map_add,map_mul,map_sub,map_neg,rename_X,rename_C,chargedCollapse,if_true,if_false,map_one,map_zero]
  have hc : (C (3/2 : ℂ) : MvPolynomial (Fin (q+1)) ℂ) = 2-C (1/2 : ℂ) := by
    calc
      C (3/2 : ℂ)=C (2-(1/2 : ℂ)) := by congr 1 <;> norm_num
      _=2-C (1/2 : ℂ) := by rw [map_sub,map_ofNat]
  rw [hc]
  ring

/-- Existing-pole case after specialization, with actual denominator
divisibility W=(X_i−w)W0. -/
theorem chargedMixed_cross_existing {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (w : ℂ) (W0 N H : MvPolynomial (Fin (q+1)) ℂ) :
    rename (chargedCollapse i j) (chargedClearedMixed i j ((X i-C w)*W0) N
      ((X i-C w)*(X j-C w)^2*H)) =
      (X i-C w)^3*rename (chargedCollapse i j)
        (chargedClearedMixed i j ((X i-C w)*W0) (N+C (3/2 : ℂ)*W0) H) := by
  rw [chargedMixed_cross_collapse i j hne]
  simp only [chargedClearedMixed,map_add,map_mul,map_sub,map_neg,rename_X,rename_C,
    chargedCollapse,if_neg hne,pow_succ,pow_zero,one_mul]
  ring

/-- Fresh-pole case: the new denominator is dW and the new numerator
dN + (3/2)W, yielding a common factor d² rather than d³. -/
theorem chargedMixed_cross_fresh {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (w : ℂ) (W N H : MvPolynomial (Fin (q+1)) ℂ) :
    rename (chargedCollapse i j) (chargedClearedMixed i j W N
      ((X i-C w)*(X j-C w)^2*H)) =
      (X i-C w)^2*rename (chargedCollapse i j)
        (chargedClearedMixed i j ((X i-C w)*W) ((X i-C w)*N+C (3/2 : ℂ)*W) H) := by
  rw [chargedMixed_cross_collapse i j hne]
  simp only [chargedClearedMixed,map_add,map_mul,map_sub,map_neg,rename_X,rename_C,
    chargedCollapse,if_neg hne,pow_succ,pow_zero,one_mul]
  ring

/-- At a true pole, first term vanishes and only numerator survives;
H already includes B. This is the exact cleared residue extraction. -/
theorem chargedMixed_at_pole {q : ℕ} (i j : Fin (q+1))
    (W N H : MvPolynomial (Fin (q+1)) ℂ)
    (eval : MvPolynomial (Fin (q+1)) ℂ→+*ℂ)
    (hW : eval W=0) :
    eval (chargedClearedMixed i j W N H)=eval N*eval H := by
  simp [chargedClearedMixed,map_add,map_mul,hW]

end FQHEResearch
