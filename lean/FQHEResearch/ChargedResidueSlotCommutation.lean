import FQHEResearch.ChargedResidueSlotShift
import FQHEResearch.ChargedOutsideExtraction

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedSlotCollapse {n : ℕ} (i : Fin (n+1)) :
    MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
  MvPolynomial.rename (chargedCollapse (chargedDoubleSlot (n+1) i 0)
    (chargedDoubleSlot (n+1) i 1))

noncomputable def chargedSlotPower {n : ℕ} (i : Fin (n+1)) (w : ℂ) (e : ℕ) :
    MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  (MvPolynomial.X x-MvPolynomial.C w)^e

theorem chargedPartial_pow_of_zero {q : ℕ} (i : Fin (q+1))
    (K : MvPolynomial (Fin (q+1)) ℂ) (hK : chargedPartial i K=0) (e : ℕ) :
    chargedPartial i (K^e)=0 := by
  induction e with
  | zero => simpa using chargedPartial_C i 1
  | succ e ih => rw [pow_succ,chargedPartial_mul,ih,hK]; ring

theorem chargedResidueLocalRow_mul_independent {n : ℕ} (κ : ℂ)
    (W N : Polynomial ℂ) (i : Fin (n+1)) (b : Fin 2)
    (K H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)
    (hx : chargedPartial (chargedDoubleSlot (n+1) i 0) K=0)
    (hy : chargedPartial (chargedDoubleSlot (n+1) i 1) K=0) :
    (chargedResidueLocalRow κ W N i b (K*H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)= @Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance K (chargedResidueLocalRow κ W N i b H) := by
  classical
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  have hx' : chargedPartial x K=0 := hx
  have hy' : chargedPartial y K=0 := hy
  have hm (P : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
      chargedClearedMixed x y (chargedLiftRow x W) (chargedLiftRow x N) (K*P) =
        K*chargedClearedMixed x y (chargedLiftRow x W) (chargedLiftRow x N) P := by
    simp only [chargedClearedMixed,chargedPartial_mul,hx',hy',zero_mul,zero_add]
    ring
  by_cases hb : b=0
  · simp only [chargedResidueLocalRow,if_pos hb]
    change MvPolynomial.C κ*chargedLiftRow x W*(K*H)+
      chargedClearedMixed x y _ _ (-(MvPolynomial.X x)*(K*H)) =
      K*(MvPolynomial.C κ*chargedLiftRow x W*H+
        chargedClearedMixed x y _ _ (-(MvPolynomial.X x)*H))
    rw [show -(MvPolynomial.X x)*(K*H)=K*(-(MvPolynomial.X x)*H) by ring,hm]
    ring
  · simpa only [chargedResidueLocalRow,if_neg hb] using hm H

theorem chargedSlotCollapse_row_other {n : ℕ} (κ : ℂ) (W N : Polynomial ℂ)
    (i j : Fin (n+1)) (hne : j≠i) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedSlotCollapse i (chargedResidueLocalRow κ W N j b H)=
      chargedResidueLocalRow κ W N j b (chargedSlotCollapse i H) := by
  classical
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  let u : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) j 0
  let v : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) j 1
  have hux : u≠x := chargedDoubleSlot_distinct_particle _ j i 0 0 hne
  have huy : u≠y := chargedDoubleSlot_distinct_particle _ j i 0 1 hne
  have hvx : v≠x := chargedDoubleSlot_distinct_particle _ j i 1 0 hne
  have hvy : v≠y := chargedDoubleSlot_distinct_particle _ j i 1 1 hne
  have hu : chargedCollapse x y u=u := if_neg huy
  have hv : chargedCollapse x y v=v := if_neg hvy
  -- Expand local-row and mixed operator definitions without expanding x/y/u/v.
  change MvPolynomial.rename (chargedCollapse x y)
      (chargedResidueLocalRow κ W N j b H) =
      chargedResidueLocalRow κ W N j b (MvPolynomial.rename (chargedCollapse x y) H)
  by_cases hb : b=0
  · simp only [chargedResidueLocalRow,if_pos hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (MvPolynomial.C κ*chargedLiftRow u W*H+
        chargedClearedMixed u v (chargedLiftRow u W) (chargedLiftRow u N) (-(MvPolynomial.X u)*H)) =
      MvPolynomial.C κ*chargedLiftRow u W*(MvPolynomial.rename (chargedCollapse x y) H)+
        chargedClearedMixed u v (chargedLiftRow u W) (chargedLiftRow u N)
          (-(MvPolynomial.X u)*MvPolynomial.rename (chargedCollapse x y) H)
    simp only [chargedClearedMixed,map_add,map_mul,map_neg,MvPolynomial.rename_C,MvPolynomial.rename_X,
      chargedLiftRow_rename,chargedPartial_rename_outside x y u hux huy,
      chargedPartial_rename_outside x y v hvx hvy,hu,hv]
    have hP : MvPolynomial.rename (chargedCollapse x y) (-(MvPolynomial.X u)*H) = -(MvPolynomial.X u)*MvPolynomial.rename (chargedCollapse x y) H := by
      simp only [map_mul,map_neg,MvPolynomial.rename_X,hu]
    simp only [←hP,chargedPartial_rename_outside x y u hux huy,chargedPartial_rename_outside x y v hvx hvy]
  · simp only [chargedResidueLocalRow,if_neg hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (chargedClearedMixed u v (chargedLiftRow u W) (chargedLiftRow u N) H) =
      chargedClearedMixed u v (chargedLiftRow u W) (chargedLiftRow u N)
        (MvPolynomial.rename (chargedCollapse x y) H)
    simp only [chargedClearedMixed,map_add,map_mul,map_neg,MvPolynomial.rename_C,MvPolynomial.rename_X,
      chargedLiftRow_rename,chargedPartial_rename_outside x y u hux huy,
      chargedPartial_rename_outside x y v hvx hvy,hu,hv]

theorem chargedCross_partial_other {n : ℕ} (i j : Fin (n+1)) (hne : j≠i)
    (b : Fin 2) (w : ℂ) :
    chargedPartial (chargedDoubleSlot (n+1) j b) (chargedDoubleCross i w)=0 := by
  have hx := chargedDoubleSlot_distinct_particle (n+1) i j 0 b (Ne.symm hne)
  have hy := chargedDoubleSlot_distinct_particle (n+1) i j 1 b (Ne.symm hne)
  simp only [chargedDoubleCross,pow_two,chargedPartial_mul,chargedPartial_sub_center,
    if_neg hx,if_neg hy,zero_mul,mul_zero,zero_add,add_zero]

theorem chargedSlotPower_partial_other {n : ℕ} (i j : Fin (n+1)) (hne : j≠i)
    (b : Fin 2) (w : ℂ) (e : ℕ) :
    chargedPartial (chargedDoubleSlot (n+1) j b) (chargedSlotPower i w e)=0 := by
  apply chargedPartial_pow_of_zero
  let u : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) j b
  let v : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  exact (chargedPartial_sub_center u v w).trans
    (if_neg (chargedDoubleSlot_distinct_particle _ i j 0 b (Ne.symm hne)))

theorem chargedSlotCollapse_cross_other {n : ℕ} (i j : Fin (n+1)) (hne : j≠i)
    (w : ℂ) :
    chargedSlotCollapse i (chargedDoubleCross j w)=chargedDoubleCross j w := by
  have hx := chargedDoubleSlot_distinct_particle (n+1) j i 0 1 hne
  have hy := chargedDoubleSlot_distinct_particle (n+1) j i 1 1 hne
  simp only [chargedSlotCollapse,chargedDoubleCross,map_mul,map_pow,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C,chargedCollapse,if_neg hx,if_neg hy]

theorem chargedSlotCollapse_power_other {n : ℕ} (i j : Fin (n+1)) (hne : j≠i)
    (w : ℂ) (e : ℕ) :
    chargedSlotCollapse i (chargedSlotPower j w e)=chargedSlotPower j w e := by
  have hx := chargedDoubleSlot_distinct_particle (n+1) j i 0 1 hne
  simp only [chargedSlotCollapse,chargedSlotPower,map_pow,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C,chargedCollapse,if_neg hx]

end FQHEResearch
