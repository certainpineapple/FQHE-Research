import FQHEResearch.ChargedB01PowerResidueHeadMaps
import FQHEResearch.ChargedResidueHeadRow

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerResidueLocalRow_tail_specialize {n : ℕ} (κ c₀ w : ℂ) (W N : ℂ[X])
    (i : Fin (n+1)) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim (n+1)) w
      (chargedPowerResidueLocalRow κ c₀ W N i.succ b H)=
      chargedPowerResidueLocalRow κ c₀ W N i b (chargedPairSpecialize (chargedDoubleDim (n+1)) w H) := by
  classical
  have hs (c : Fin 2) : (chargedDoubleSlot (n+2) i.succ c : Fin (chargedDoubleDim (n+1)+1+1)) = (chargedDoubleSlot (n+1) i c : Fin (chargedDoubleDim n+1+1)).succ.succ := rfl
  have hl (c : Fin 2) (p : ℂ[X]) : chargedPairSpecialize (chargedDoubleDim (n+1)) w (chargedLiftRow (chargedDoubleSlot (n+1) i c).succ.succ p) = chargedLiftRow (chargedDoubleSlot (n+1) i c) p := chargedPairSpecialize_lift_tail (q:=chargedDoubleDim n+1) w (chargedDoubleSlot (n+1) i c) p
  have hp (c : Fin 2) (p : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) : chargedPairSpecialize (chargedDoubleDim (n+1)) w (chargedPartial (chargedDoubleSlot (n+1) i c).succ.succ p) = chargedPartial (chargedDoubleSlot (n+1) i c) (chargedPairSpecialize (chargedDoubleDim (n+1)) w p) := chargedPairSpecialize_partial_tail (q:=chargedDoubleDim n+1) w (chargedDoubleSlot (n+1) i c) p
  by_cases h : b=0 <;> simp only [chargedPowerResidueLocalRow,h,if_true,if_false,
    hs,chargedPowerClearedMixed,map_add,map_mul,map_neg,
    chargedPairSpecialize_C,chargedPairSpecialize_X_tail,hl,hp] <;> rfl

theorem chargedPowerResidueRows_tail_specialize {n : ℕ} (κ c₀ w : ℂ) (W N : ℂ[X])
    (b : Fin 2) (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim (n+1)) w
      (chargedPowerResidueRows κ c₀ W N (Fin.cons b ε) (l.map Fin.succ) H)=
      chargedPowerResidueRows κ c₀ W N ε l (chargedPairSpecialize (chargedDoubleDim (n+1)) w H) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,chargedPowerResidueRows,Fin.cons_succ,chargedPowerResidueLocalRow_tail_specialize,ih]

theorem chargedPowerResidueRows_tail_headX {n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (b : Fin 2) (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPowerResidueRows κ c₀ W N (Fin.cons b ε) (l.map Fin.succ)
      ((MvPolynomial.X (0 : Fin (chargedDoubleDim (n+1)+1+1)) : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ)*H)=
      @Mul.mul (MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) inferInstance (MvPolynomial.X 0) (chargedPowerResidueRows κ c₀ W N (Fin.cons b ε) (l.map Fin.succ) H) := by
  apply chargedPowerResidueRows_mul_independent
  intro i hi c
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  rw [chargedPartial_X,if_neg]
  exact chargedDoubleSlot_distinct_particle _ 0 j.succ 0 c (Ne.symm (Fin.succ_ne_zero j))

/-- Tail row choice ignores the component of the removed head. -/
theorem chargedPowerResidueRows_tail_component {n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (b c : Fin 2) (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPowerResidueRows κ c₀ W N (Fin.cons b ε) (l.map Fin.succ) H=
      chargedPowerResidueRows κ c₀ W N (Fin.cons c ε) (l.map Fin.succ) H := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,chargedPowerResidueRows,Fin.cons_succ,ih]

theorem chargedPowerResidueLocalRow_pole0 {n : ℕ} (κ c₀ w : ℂ) (W N : ℂ[X])
    (hW : W.eval w=0) (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim (n+1)) w
      (chargedPowerResidueLocalRow κ c₀ W N 0 0 H)=
      -MvPolynomial.C (w*N.eval w)*chargedPairSpecialize (chargedDoubleDim (n+1)) w H := by
  simp [chargedPowerResidueLocalRow,chargedDoubleSlot,chargedPowerClearedMixed,map_add,map_mul,map_neg,
    chargedPairSpecialize_C,chargedPairSpecialize_X_zero,chargedPairSpecialize_lift_zero,hW]
  <;> ring

theorem chargedPowerResidueLocalRow_pole1 {n : ℕ} (κ c₀ w : ℂ) (W N : ℂ[X])
    (hW : W.eval w=0) (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim (n+1)) w
      (chargedPowerResidueLocalRow κ c₀ W N 0 1 H)=
      MvPolynomial.C (N.eval w)*chargedPairSpecialize (chargedDoubleDim (n+1)) w H := by
  simp [chargedPowerResidueLocalRow,chargedDoubleSlot,chargedPowerClearedMixed,map_add,map_mul,map_neg,
    chargedPairSpecialize_lift_zero,hW]

theorem chargedPowerClearedMixed_neg {q : ℕ} (c₀ : ℂ) (i j : Fin (q+1))
    (W N H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerClearedMixed c₀ i j W N (-H)= -chargedPowerClearedMixed c₀ i j W N H := by
  have h0 (i : Fin (q+1)) : chargedPartial i 0=0 := by simpa using chargedPartial_C i 0
  have hneg (i : Fin (q+1)) : chargedPartial i (-H)= -chargedPartial i H := by
    rw [←zero_sub H,chargedPartial_sub,h0,zero_sub]
  simp only [chargedPowerClearedMixed,hneg]
  ring

/-- Fresh generic point: if actual B tensor vanishes identically, the
paired head component sum is just κW F before any specialization. -/
theorem chargedPowerResidueLocalRow_head_cancel {n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPowerResidueLocalRow κ c₀ W N 0 0 H+
      chargedPowerResidueLocalRow κ c₀ W N 0 1 ((MvPolynomial.X (0 : Fin (chargedDoubleDim (n+1)+1+1)) : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ)*H)=
      MvPolynomial.C κ*chargedLiftRow (0 : Fin (chargedDoubleDim (n+1)+1+1)) W*H := by
  have hslot : (chargedDoubleSlot (n+2) 0 0 : Fin (chargedDoubleDim (n+1)+1+1)) = (0 : Fin (chargedDoubleDim (n+1)+1+1)) := rfl
  simp only [chargedPowerResidueLocalRow,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false,if_true,hslot]
  rw [neg_mul,chargedPowerClearedMixed_neg]
  ring

end FQHEResearch
