import FQHEResearch.ChargedB01PowerDoubleCopyComponent
import FQHEResearch.ChargedResidueSlotShift

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedPowerDoubleCross {n : ℕ} (power : ℕ) (i : Fin (n+1)) (w : ℂ) :
    MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  (MvPolynomial.X x-MvPolynomial.C w)*(MvPolynomial.X y-MvPolynomial.C w)^power

theorem chargedPowerResidueLocalRow_shift_existing {n : ℕ} (power : ℕ) (hp : 1≤power) (κ c₀ w : ℂ)
    (W0 N : ℂ[X]) (i : Fin (n+1)) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
    let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
    MvPolynomial.rename (chargedCollapse x y)
      (chargedPowerResidueLocalRow κ c₀ ((X-C w)*W0) N i b (chargedPowerDoubleCross power i w*H)) =
      (MvPolynomial.X x-MvPolynomial.C w)^(power+1) *
      MvPolynomial.rename (chargedCollapse x y)
        (chargedPowerResidueLocalRow κ c₀ ((X-C w)*W0) (N+C ((power:ℂ)-c₀)*W0) i b H) := by
  classical
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  let d : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ := MvPolynomial.X x-MvPolynomial.C w
  have hxy : x≠y := chargedDoubleSlot_xy_ne _ i
  have hW : chargedLiftRow x ((X-C w)*W0)=d*chargedLiftRow x W0 := by
    simp [d,chargedLiftRow_mul,chargedLiftRow_sub,chargedLiftRow_X,chargedLiftRow_C]
  have hN : chargedLiftRow x (N+C ((power:ℂ)-c₀)*W0)=chargedLiftRow x N+
      MvPolynomial.C ((power:ℂ)-c₀)*chargedLiftRow x W0 := by
    simp only [chargedLiftRow_add,chargedLiftRow_mul,chargedLiftRow_C]
  have hd : MvPolynomial.rename (chargedCollapse x y) (chargedPowerDoubleCross power i w)=d^(power+1) := by
    have hxx : chargedCollapse x y x=x := if_neg hxy
    have hyx : chargedCollapse x y y=x := if_pos rfl
    rw [show chargedPowerDoubleCross power i w=(MvPolynomial.X x-MvPolynomial.C w)*(MvPolynomial.X y-MvPolynomial.C w)^power by rfl]
    simp only [map_mul,map_pow,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C,hxx,hyx]
    dsimp only [d]
    rw [pow_succ]
    ring
  by_cases hb : b=0
  · simp only [chargedPowerResidueLocalRow,if_pos hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (MvPolynomial.C κ*chargedLiftRow x ((X-C w)*W0)*(chargedPowerDoubleCross power i w*H)+
        chargedPowerClearedMixed c₀ x y (chargedLiftRow x ((X-C w)*W0)) (chargedLiftRow x N)
          (-(MvPolynomial.X x)*(chargedPowerDoubleCross power i w*H))) =
      d^(power+1)*MvPolynomial.rename (chargedCollapse x y)
        (MvPolynomial.C κ*chargedLiftRow x ((X-C w)*W0)*H+
         chargedPowerClearedMixed c₀ x y (chargedLiftRow x ((X-C w)*W0))
           (chargedLiftRow x (N+C ((power:ℂ)-c₀)*W0)) (-(MvPolynomial.X x)*H))
    rw [show -(MvPolynomial.X x)*(chargedPowerDoubleCross power i w*H)=
      chargedPowerDoubleCross power i w*(-(MvPolynomial.X x)*H) by ring,hW,hN]
    simp only [map_add,map_mul,hd]
    rw [show chargedPowerDoubleCross power i w =
      d*(MvPolynomial.X y-MvPolynomial.C w)^power by rfl,
      chargedPowerMixed_cross_existing x y hxy power hp c₀]
    -- After exact shift, common d³ factors; ring closes κ coefficient.
    ring
  · simp only [chargedPowerResidueLocalRow,if_neg hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (chargedPowerClearedMixed c₀ x y (chargedLiftRow x ((X-C w)*W0)) (chargedLiftRow x N)
        (chargedPowerDoubleCross power i w*H)) =
      d^(power+1)*MvPolynomial.rename (chargedCollapse x y)
        (chargedPowerClearedMixed c₀ x y (chargedLiftRow x ((X-C w)*W0))
          (chargedLiftRow x (N+C ((power:ℂ)-c₀)*W0)) H)
    rw [hW,hN]
    exact chargedPowerMixed_cross_existing x y hxy power hp c₀ w _ _ H

theorem chargedPowerResidueLocalRow_shift_fresh {n : ℕ} (power : ℕ) (hp : 1≤power) (κ c₀ w : ℂ)
    (W N : ℂ[X]) (i : Fin (n+1)) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
    let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
    MvPolynomial.rename (chargedCollapse x y)
      (chargedPowerResidueLocalRow κ c₀ W N i b (chargedPowerDoubleCross power i w*H)) =
      (MvPolynomial.X x-MvPolynomial.C w)^power *
      MvPolynomial.rename (chargedCollapse x y)
        (chargedPowerResidueLocalRow κ c₀ ((X-C w)*W) ((X-C w)*N+C ((power:ℂ)-c₀)*W) i b H) := by
  classical
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  let d : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ := MvPolynomial.X x-MvPolynomial.C w
  have hxy : x≠y := chargedDoubleSlot_xy_ne _ i
  have hW : chargedLiftRow x ((X-C w)*W)=d*chargedLiftRow x W := by
    simp [d,chargedLiftRow_mul,chargedLiftRow_sub,chargedLiftRow_X,chargedLiftRow_C]
  have hN : chargedLiftRow x ((X-C w)*N+C ((power:ℂ)-c₀)*W)=d*chargedLiftRow x N+
      MvPolynomial.C ((power:ℂ)-c₀)*chargedLiftRow x W := by
    simp only [d,chargedLiftRow_add,chargedLiftRow_mul,chargedLiftRow_sub,chargedLiftRow_X,chargedLiftRow_C]
  have hd : MvPolynomial.rename (chargedCollapse x y) (chargedPowerDoubleCross power i w)=d^(power+1) := by
    have hxx : chargedCollapse x y x=x := if_neg hxy
    have hyx : chargedCollapse x y y=x := if_pos rfl
    rw [show chargedPowerDoubleCross power i w=(MvPolynomial.X x-MvPolynomial.C w)*(MvPolynomial.X y-MvPolynomial.C w)^power by rfl]
    simp only [map_mul,map_pow,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C,hxx,hyx]
    dsimp only [d]
    rw [pow_succ]
    ring
  have hd' : MvPolynomial.rename (chargedCollapse x y) d=d := by
    simp [d,chargedCollapse,hxy]
  by_cases hb : b=0
  · simp only [chargedPowerResidueLocalRow,if_pos hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (MvPolynomial.C κ*chargedLiftRow x W*(chargedPowerDoubleCross power i w*H)+
        chargedPowerClearedMixed c₀ x y (chargedLiftRow x W) (chargedLiftRow x N)
          (-(MvPolynomial.X x)*(chargedPowerDoubleCross power i w*H))) =
      d^power*MvPolynomial.rename (chargedCollapse x y)
        (MvPolynomial.C κ*chargedLiftRow x ((X-C w)*W)*H+
         chargedPowerClearedMixed c₀ x y (chargedLiftRow x ((X-C w)*W))
           (chargedLiftRow x ((X-C w)*N+C ((power:ℂ)-c₀)*W)) (-(MvPolynomial.X x)*H))
    rw [show -(MvPolynomial.X x)*(chargedPowerDoubleCross power i w*H)=
      chargedPowerDoubleCross power i w*(-(MvPolynomial.X x)*H) by ring,hW,hN]
    simp only [map_add,map_mul,hd,hd']
    rw [show chargedPowerDoubleCross power i w =
      d*(MvPolynomial.X y-MvPolynomial.C w)^power by rfl,
      chargedPowerMixed_cross_fresh x y hxy power hp c₀]
    simp only [pow_succ]
    ring
  · simp only [chargedPowerResidueLocalRow,if_neg hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (chargedPowerClearedMixed c₀ x y (chargedLiftRow x W) (chargedLiftRow x N)
        (chargedPowerDoubleCross power i w*H)) =
      d^power*MvPolynomial.rename (chargedCollapse x y)
        (chargedPowerClearedMixed c₀ x y (chargedLiftRow x ((X-C w)*W))
          (chargedLiftRow x ((X-C w)*N+C ((power:ℂ)-c₀)*W)) H)
    rw [hW,hN]
    exact chargedPowerMixed_cross_fresh x y hxy power hp c₀ w _ _ H

end FQHEResearch
