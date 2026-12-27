import FQHEResearch.ChargedTwoCopyResidue
import FQHEResearch.ChargedWClearedRow

namespace FQHEResearch
open Polynomial

theorem chargedDoubleSlot_distinct_particle (n : ℕ) (i j : Fin n)
    (b c : Fin 2) (hne : i≠j) :
    chargedDoubleSlot n i b≠chargedDoubleSlot n j c := by
  intro h
  apply hne
  have he := congrArg (chargedDoubleDiag n) h
  simpa only [chargedDoubleDiag_slot] using he

theorem chargedDoubleSlot_xy_ne (n : ℕ) (i : Fin n) :
    chargedDoubleSlot n i 0≠chargedDoubleSlot n i 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ ?_ i
    · simp only [chargedDoubleSlot,Fin.cases_zero,if_pos rfl]
      have h : (1 : Fin 2)≠0 := by decide
      rw [if_neg h]
      intro he
      have hv := congrArg Fin.val he
      change 0=1 at hv
      omega
    · intro j
      simp only [chargedDoubleSlot,Fin.cases_succ]
      intro he
      exact (ih j) (Fin.succ_inj.mp (Fin.succ_inj.mp he))

theorem chargedLiftRow_X {q : ℕ} (i : Fin (q+1)) :
    chargedLiftRow i (X : ℂ[X])=MvPolynomial.X i := by
  simp [chargedLiftRow]

noncomputable def chargedDoubleCross {n : ℕ} (i : Fin (n+1)) (w : ℂ) :
    MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  (MvPolynomial.X x-MvPolynomial.C w)*(MvPolynomial.X y-MvPolynomial.C w)^2

theorem chargedResidueLocalRow_shift_existing {n : ℕ} (κ w : ℂ)
    (W0 N : ℂ[X]) (i : Fin (n+1)) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
    let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
    MvPolynomial.rename (chargedCollapse x y)
      (chargedResidueLocalRow κ ((X-C w)*W0) N i b (chargedDoubleCross i w*H)) =
      (MvPolynomial.X x-MvPolynomial.C w)^3 *
      MvPolynomial.rename (chargedCollapse x y)
        (chargedResidueLocalRow κ ((X-C w)*W0) (N+C (3/2)*W0) i b H) := by
  classical
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  let d : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ := MvPolynomial.X x-MvPolynomial.C w
  have hxy : x≠y := chargedDoubleSlot_xy_ne _ i
  have hW : chargedLiftRow x ((X-C w)*W0)=d*chargedLiftRow x W0 := by
    simp [d,chargedLiftRow_mul,chargedLiftRow_sub,chargedLiftRow_X,chargedLiftRow_C]
  have hN : chargedLiftRow x (N+C (3/2)*W0)=chargedLiftRow x N+
      MvPolynomial.C (3/2 : ℂ)*chargedLiftRow x W0 := by
    simp [chargedLiftRow_add,chargedLiftRow_mul,chargedLiftRow_C]
  have hd : MvPolynomial.rename (chargedCollapse x y) (chargedDoubleCross i w)=d^3 := by
    have hxx : chargedCollapse x y x=x := if_neg hxy
    have hyx : chargedCollapse x y y=x := if_pos rfl
    rw [show chargedDoubleCross i w=(MvPolynomial.X x-MvPolynomial.C w)*(MvPolynomial.X y-MvPolynomial.C w)^2 by rfl]
    simp only [map_mul,map_pow,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C,hxx,hyx]
    dsimp only [d]
    ring
  by_cases hb : b=0
  · simp only [chargedResidueLocalRow,if_pos hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (MvPolynomial.C κ*chargedLiftRow x ((X-C w)*W0)*(chargedDoubleCross i w*H)+
        chargedClearedMixed x y (chargedLiftRow x ((X-C w)*W0)) (chargedLiftRow x N)
          (-(MvPolynomial.X x)*(chargedDoubleCross i w*H))) =
      d^3*MvPolynomial.rename (chargedCollapse x y)
        (MvPolynomial.C κ*chargedLiftRow x ((X-C w)*W0)*H+
         chargedClearedMixed x y (chargedLiftRow x ((X-C w)*W0))
           (chargedLiftRow x (N+C (3/2)*W0)) (-(MvPolynomial.X x)*H))
    rw [show -(MvPolynomial.X x)*(chargedDoubleCross i w*H)=
      chargedDoubleCross i w*(-(MvPolynomial.X x)*H) by ring,hW,hN]
    simp only [map_add,map_mul,hd]
    rw [show chargedDoubleCross i w =
      d*(MvPolynomial.X y-MvPolynomial.C w)^2 by rfl,
      chargedMixed_cross_existing x y hxy]
    -- After exact shift, common d³ factors; ring closes κ coefficient.
    ring
  · simp only [chargedResidueLocalRow,if_neg hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (chargedClearedMixed x y (chargedLiftRow x ((X-C w)*W0)) (chargedLiftRow x N)
        (chargedDoubleCross i w*H)) =
      d^3*MvPolynomial.rename (chargedCollapse x y)
        (chargedClearedMixed x y (chargedLiftRow x ((X-C w)*W0))
          (chargedLiftRow x (N+C (3/2)*W0)) H)
    rw [hW,hN]
    exact chargedMixed_cross_existing x y hxy w _ _ H

theorem chargedResidueLocalRow_shift_fresh {n : ℕ} (κ w : ℂ)
    (W N : ℂ[X]) (i : Fin (n+1)) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
    let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
    MvPolynomial.rename (chargedCollapse x y)
      (chargedResidueLocalRow κ W N i b (chargedDoubleCross i w*H)) =
      (MvPolynomial.X x-MvPolynomial.C w)^2 *
      MvPolynomial.rename (chargedCollapse x y)
        (chargedResidueLocalRow κ ((X-C w)*W) ((X-C w)*N+C (3/2)*W) i b H) := by
  classical
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  let d : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ := MvPolynomial.X x-MvPolynomial.C w
  have hxy : x≠y := chargedDoubleSlot_xy_ne _ i
  have hW : chargedLiftRow x ((X-C w)*W)=d*chargedLiftRow x W := by
    simp [d,chargedLiftRow_mul,chargedLiftRow_sub,chargedLiftRow_X,chargedLiftRow_C]
  have hN : chargedLiftRow x ((X-C w)*N+C (3/2)*W)=d*chargedLiftRow x N+
      MvPolynomial.C (3/2 : ℂ)*chargedLiftRow x W := by
    simp [d,chargedLiftRow_add,chargedLiftRow_mul,chargedLiftRow_sub,chargedLiftRow_X,chargedLiftRow_C]
  have hd : MvPolynomial.rename (chargedCollapse x y) (chargedDoubleCross i w)=d^3 := by
    have hxx : chargedCollapse x y x=x := if_neg hxy
    have hyx : chargedCollapse x y y=x := if_pos rfl
    rw [show chargedDoubleCross i w=(MvPolynomial.X x-MvPolynomial.C w)*(MvPolynomial.X y-MvPolynomial.C w)^2 by rfl]
    simp only [map_mul,map_pow,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C,hxx,hyx]
    dsimp only [d]
    ring
  have hd' : MvPolynomial.rename (chargedCollapse x y) d=d := by
    simp [d,chargedCollapse,hxy]
  by_cases hb : b=0
  · simp only [chargedResidueLocalRow,if_pos hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (MvPolynomial.C κ*chargedLiftRow x W*(chargedDoubleCross i w*H)+
        chargedClearedMixed x y (chargedLiftRow x W) (chargedLiftRow x N)
          (-(MvPolynomial.X x)*(chargedDoubleCross i w*H))) =
      d^2*MvPolynomial.rename (chargedCollapse x y)
        (MvPolynomial.C κ*chargedLiftRow x ((X-C w)*W)*H+
         chargedClearedMixed x y (chargedLiftRow x ((X-C w)*W))
           (chargedLiftRow x ((X-C w)*N+C (3/2)*W)) (-(MvPolynomial.X x)*H))
    rw [show -(MvPolynomial.X x)*(chargedDoubleCross i w*H)=
      chargedDoubleCross i w*(-(MvPolynomial.X x)*H) by ring,hW,hN]
    simp only [map_add,map_mul,hd,hd']
    rw [show chargedDoubleCross i w =
      d*(MvPolynomial.X y-MvPolynomial.C w)^2 by rfl,
      chargedMixed_cross_fresh x y hxy]
    ring
  · simp only [chargedResidueLocalRow,if_neg hb]
    change MvPolynomial.rename (chargedCollapse x y)
      (chargedClearedMixed x y (chargedLiftRow x W) (chargedLiftRow x N)
        (chargedDoubleCross i w*H)) =
      d^2*MvPolynomial.rename (chargedCollapse x y)
        (chargedClearedMixed x y (chargedLiftRow x ((X-C w)*W))
          (chargedLiftRow x ((X-C w)*N+C (3/2)*W)) H)
    rw [hW,hN]
    exact chargedMixed_cross_fresh x y hxy w _ _ H

end FQHEResearch
