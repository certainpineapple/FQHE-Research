import FQHEResearch.ChargedB01PowerResidueSlotShift
import FQHEResearch.ChargedResidueSlotCommutation

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerSlotCollapse_row_other {n : ℕ} (κ c₀ : ℂ) (W N : Polynomial ℂ)
    (i j : Fin (n+1)) (hne : j≠i) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedSlotCollapse i (chargedPowerResidueLocalRow κ c₀ W N j b H)=
      chargedPowerResidueLocalRow κ c₀ W N j b (chargedSlotCollapse i H) := by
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
      (chargedPowerResidueLocalRow κ c₀ W N j b H) =
      chargedPowerResidueLocalRow κ c₀ W N j b (MvPolynomial.rename (chargedCollapse x y) H)
  by_cases hb : b=0
  · simp only [chargedPowerResidueLocalRow,if_pos hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (MvPolynomial.C κ*chargedLiftRow u W*H+
        chargedPowerClearedMixed c₀ u v (chargedLiftRow u W) (chargedLiftRow u N) (-(MvPolynomial.X u)*H)) =
      MvPolynomial.C κ*chargedLiftRow u W*(MvPolynomial.rename (chargedCollapse x y) H)+
        chargedPowerClearedMixed c₀ u v (chargedLiftRow u W) (chargedLiftRow u N)
          (-(MvPolynomial.X u)*MvPolynomial.rename (chargedCollapse x y) H)
    simp only [chargedPowerClearedMixed,map_add,map_mul,map_neg,MvPolynomial.rename_C,MvPolynomial.rename_X,
      chargedLiftRow_rename,chargedPartial_rename_outside x y u hux huy,
      chargedPartial_rename_outside x y v hvx hvy,hu,hv]
    have hP : MvPolynomial.rename (chargedCollapse x y) (-(MvPolynomial.X u)*H) = -(MvPolynomial.X u)*MvPolynomial.rename (chargedCollapse x y) H := by
      simp only [map_mul,map_neg,MvPolynomial.rename_X,hu]
    simp only [←hP,chargedPartial_rename_outside x y u hux huy,chargedPartial_rename_outside x y v hvx hvy]
  · simp only [chargedPowerResidueLocalRow,if_neg hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (chargedPowerClearedMixed c₀ u v (chargedLiftRow u W) (chargedLiftRow u N) H) =
      chargedPowerClearedMixed c₀ u v (chargedLiftRow u W) (chargedLiftRow u N)
        (MvPolynomial.rename (chargedCollapse x y) H)
    simp only [chargedPowerClearedMixed,map_add,map_mul,map_neg,MvPolynomial.rename_C,MvPolynomial.rename_X,
      chargedLiftRow_rename,chargedPartial_rename_outside x y u hux huy,
      chargedPartial_rename_outside x y v hvx hvy,hu,hv]

theorem chargedPowerCross_partial_other {n : ℕ} (power : ℕ) (i j : Fin (n+1)) (hne : j≠i)
    (b : Fin 2) (w : ℂ) :
    chargedPartial (chargedDoubleSlot (n+1) j b) (chargedPowerDoubleCross power i w)=0 := by
  have hx := chargedDoubleSlot_distinct_particle (n+1) i j 0 b (Ne.symm hne)
  have hy := chargedDoubleSlot_distinct_particle (n+1) i j 1 b (Ne.symm hne)
  simp only [chargedPowerDoubleCross,chargedB01Partial_pow,chargedPartial_mul,chargedPartial_sub_center,
    if_neg hx,if_neg hy,zero_mul,mul_zero,zero_add,add_zero]

theorem chargedPowerSlotCollapse_cross_other {n : ℕ} (power : ℕ) (i j : Fin (n+1)) (hne : j≠i)
    (w : ℂ) :
    chargedSlotCollapse i (chargedPowerDoubleCross power j w)=chargedPowerDoubleCross power j w := by
  have hx := chargedDoubleSlot_distinct_particle (n+1) j i 0 1 hne
  have hy := chargedDoubleSlot_distinct_particle (n+1) j i 1 1 hne
  simp only [chargedSlotCollapse,chargedPowerDoubleCross,map_mul,map_pow,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C,chargedCollapse,if_neg hx,if_neg hy]


end FQHEResearch
