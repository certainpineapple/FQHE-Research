import FQHEResearch.ChargedLiftRow

namespace FQHEResearch
open MvPolynomial
open scoped Polynomial

theorem chargedRowAt_pair_expand {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (A₁ B₁ A₂ B₂ : Polynomial ℂ) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowAt i A₁ B₁ (chargedRowAt j A₂ B₂ p) =
      chargedLiftRow i A₁*chargedLiftRow j A₂*p +
      chargedLiftRow i A₁*chargedLiftRow j B₂*chargedPartial j p +
      chargedLiftRow i B₁*chargedLiftRow j A₂*chargedPartial i p +
      chargedLiftRow i B₁*chargedLiftRow j B₂*chargedPartial i (chargedPartial j p) := by
  simp only [chargedRowAt,chargedPartial_add,chargedPartial_mul,
    chargedPartial_lift_other i j (Ne.symm hne)]
  ring

/-- Generic polynomial extraction once jets have been expanded:
all Hx, Hy, Hxy terms disappear except the explicit first-order
mixed row coefficient derivative. -/
theorem chargedPairJets_extract {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (A Y Xc B H : MvPolynomial (Fin (q+1)) ℂ)
    (hB : rename (chargedCollapse i j) B=0) :
    rename (chargedCollapse i j)
      (chargedPartial j
        ((chargedDifference i j)^2*(A*H+Y*chargedPartial j H+Xc*chargedPartial i H+
          B*chargedPartial i (chargedPartial j H))+
         2*chargedDifference i j*((Y-Xc)*H+B*(chargedPartial i H-chargedPartial j H))-
         2*B*H)) =
      2*rename (chargedCollapse i j) (Y-Xc)*rename (chargedCollapse i j) H-
        2*rename (chargedCollapse i j) (chargedPartial j B)*rename (chargedCollapse i j) H := by
  have hd : rename (chargedCollapse i j) (chargedDifference i j)=0 := by
    simp [chargedDifference,chargedCollapse,hne]
  have h2 : chargedPartial j (2 : MvPolynomial (Fin (q+1)) ℂ)=0 := by
    simpa using chargedPartial_C j 2
  simp only [pow_two,chargedPartial_add,chargedPartial_sub,chargedPartial_mul,h2,
    chargedPartial_difference_right i j hne,map_add,map_sub,map_mul,map_zero,map_one,map_ofNat,hd,hB]
  ring

/-- Actual pair antisymmetric projected operator on N electron variables:
quotient coefficient obtained by derivative then collapse. -/
theorem chargedRowAt_pair_coincidence {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (A₁ B₁ A₂ B₂ : Polynomial ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    rename (chargedCollapse i j) (chargedPartial j
      (chargedRowAt i A₁ B₁ (chargedRowAt j A₂ B₂ ((chargedDifference i j)^2*H)) -
        chargedRowAt i A₂ B₂ (chargedRowAt j A₁ B₁ ((chargedDifference i j)^2*H)))) =
      (4*(chargedLiftRow i A₁*chargedLiftRow i B₂-chargedLiftRow i A₂*chargedLiftRow i B₁)+
        2*(chargedLiftRow i B₁.derivative*chargedLiftRow i B₂-
          chargedLiftRow i B₂.derivative*chargedLiftRow i B₁)) * rename (chargedCollapse i j) H := by
  let A := chargedLiftRow i A₁*chargedLiftRow j A₂-chargedLiftRow i A₂*chargedLiftRow j A₁
  let Y := chargedLiftRow i A₁*chargedLiftRow j B₂-chargedLiftRow i A₂*chargedLiftRow j B₁
  let Xc := chargedLiftRow i B₁*chargedLiftRow j A₂-chargedLiftRow i B₂*chargedLiftRow j A₁
  let B := chargedLiftRow i B₁*chargedLiftRow j B₂-chargedLiftRow i B₂*chargedLiftRow j B₁
  have he :
      chargedRowAt i A₁ B₁ (chargedRowAt j A₂ B₂ ((chargedDifference i j)^2*H)) -
        chargedRowAt i A₂ B₂ (chargedRowAt j A₁ B₁ ((chargedDifference i j)^2*H)) =
      (chargedDifference i j)^2*(A*H+Y*chargedPartial j H+Xc*chargedPartial i H+
          B*chargedPartial i (chargedPartial j H))+
         2*chargedDifference i j*((Y-Xc)*H+B*(chargedPartial i H-chargedPartial j H))-
         2*B*H := by
    rw [chargedRowAt_pair_expand i j hne,chargedRowAt_pair_expand i j hne,
      chargedPairJet_mixed i j hne,chargedPairJet_left i j hne,chargedPairJet_right i j hne]
    dsimp [A,Y,Xc,B]
    ring
  have hb : rename (chargedCollapse i j) B=0 := by
    dsimp [B]
    simp only [map_sub,map_mul,chargedLiftRow_rename,chargedCollapse,if_pos rfl,if_neg hne,if_true]
    ring
  rw [he,chargedPairJets_extract i j hne A Y Xc B H hb]
  simp only [Y,Xc,B,chargedPartial_sub,chargedPartial_mul,
    chargedPartial_lift_other j i hne,chargedPartial_lift_same,zero_mul,zero_add,
    map_sub,map_mul,chargedLiftRow_rename,chargedCollapse,if_pos rfl,if_neg hne,if_true]
  ring

end FQHEResearch
