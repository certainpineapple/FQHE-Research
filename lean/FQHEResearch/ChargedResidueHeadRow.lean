import FQHEResearch.ChargedResidueHeadMaps
import FQHEResearch.ChargedPairSpecializationRows
import FQHEResearch.ChargedPairReductionCoefficient

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedResidueLocalRow_add {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (i : Fin (n+1)) (b : Fin 2)
    (H K : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedResidueLocalRow κ W N i b (H+K)=
      chargedResidueLocalRow κ W N i b H+chargedResidueLocalRow κ W N i b K := by
  classical
  by_cases h : b=0 <;>
    simp only [chargedResidueLocalRow,h,if_true,if_false,chargedClearedMixed,
      mul_add,chargedPartial_add] <;> ring

theorem chargedResidueRows_add {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H K : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedResidueRows κ W N ε l (H+K)=
      chargedResidueRows κ W N ε l H+chargedResidueRows κ W N ε l K := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedResidueRows,ih,chargedResidueLocalRow_add]

theorem chargedResidueRows_C_mul {n : ℕ} (κ c : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedResidueRows κ W N ε l (MvPolynomial.C c*H)=
      MvPolynomial.C c*(chargedResidueRows κ W N ε l H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) := by
  apply chargedResidueRows_mul_independent
  intro j hj b
  exact chargedPartial_C _ c

theorem chargedResidueRows_sub {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H K : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedResidueRows κ W N ε l (H-K)=
      chargedResidueRows κ W N ε l H-chargedResidueRows κ W N ε l K := by
  apply eq_sub_of_add_eq
  rw [←chargedResidueRows_add,sub_add_cancel]

theorem chargedResidueLocalRow_tail_specialize {n : ℕ} (κ w : ℂ) (W N : ℂ[X])
    (i : Fin (n+1)) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim (n+1)) w
      (chargedResidueLocalRow κ W N i.succ b H)=
      chargedResidueLocalRow κ W N i b (chargedPairSpecialize (chargedDoubleDim (n+1)) w H) := by
  classical
  have hs (c : Fin 2) : (chargedDoubleSlot (n+2) i.succ c : Fin (chargedDoubleDim (n+1)+1+1)) = (chargedDoubleSlot (n+1) i c : Fin (chargedDoubleDim n+1+1)).succ.succ := rfl
  have hl (c : Fin 2) (p : ℂ[X]) : chargedPairSpecialize (chargedDoubleDim (n+1)) w (chargedLiftRow (chargedDoubleSlot (n+1) i c).succ.succ p) = chargedLiftRow (chargedDoubleSlot (n+1) i c) p := chargedPairSpecialize_lift_tail (q:=chargedDoubleDim n+1) w (chargedDoubleSlot (n+1) i c) p
  have hp (c : Fin 2) (p : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) : chargedPairSpecialize (chargedDoubleDim (n+1)) w (chargedPartial (chargedDoubleSlot (n+1) i c).succ.succ p) = chargedPartial (chargedDoubleSlot (n+1) i c) (chargedPairSpecialize (chargedDoubleDim (n+1)) w p) := chargedPairSpecialize_partial_tail (q:=chargedDoubleDim n+1) w (chargedDoubleSlot (n+1) i c) p
  by_cases h : b=0 <;> simp only [chargedResidueLocalRow,h,if_true,if_false,
    hs,chargedClearedMixed,map_add,map_mul,map_neg,
    chargedPairSpecialize_C,chargedPairSpecialize_X_tail,hl,hp] <;> rfl

theorem chargedResidueRows_tail_specialize {n : ℕ} (κ w : ℂ) (W N : ℂ[X])
    (b : Fin 2) (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim (n+1)) w
      (chargedResidueRows κ W N (Fin.cons b ε) (l.map Fin.succ) H)=
      chargedResidueRows κ W N ε l (chargedPairSpecialize (chargedDoubleDim (n+1)) w H) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,chargedResidueRows,Fin.cons_succ,chargedResidueLocalRow_tail_specialize,ih]

theorem chargedResidueRows_tail_headX {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (b : Fin 2) (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedResidueRows κ W N (Fin.cons b ε) (l.map Fin.succ)
      ((MvPolynomial.X (0 : Fin (chargedDoubleDim (n+1)+1+1)) : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ)*H)=
      @Mul.mul (MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) inferInstance (MvPolynomial.X 0) (chargedResidueRows κ W N (Fin.cons b ε) (l.map Fin.succ) H) := by
  apply chargedResidueRows_mul_independent
  intro i hi c
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  rw [chargedPartial_X,if_neg]
  exact chargedDoubleSlot_distinct_particle _ 0 j.succ 0 c (Ne.symm (Fin.succ_ne_zero j))

/-- Tail row choice ignores the component of the removed head. -/
theorem chargedResidueRows_tail_component {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (b c : Fin 2) (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedResidueRows κ W N (Fin.cons b ε) (l.map Fin.succ) H=
      chargedResidueRows κ W N (Fin.cons c ε) (l.map Fin.succ) H := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,chargedResidueRows,Fin.cons_succ,ih]

theorem chargedResidueLocalRow_pole0 {n : ℕ} (κ w : ℂ) (W N : ℂ[X])
    (hW : W.eval w=0) (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim (n+1)) w
      (chargedResidueLocalRow κ W N 0 0 H)=
      -MvPolynomial.C (w*N.eval w)*chargedPairSpecialize (chargedDoubleDim (n+1)) w H := by
  simp [chargedResidueLocalRow,chargedDoubleSlot,chargedClearedMixed,map_add,map_mul,map_neg,
    chargedPairSpecialize_C,chargedPairSpecialize_X_zero,chargedPairSpecialize_lift_zero,hW]
  <;> ring

theorem chargedResidueLocalRow_pole1 {n : ℕ} (κ w : ℂ) (W N : ℂ[X])
    (hW : W.eval w=0) (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim (n+1)) w
      (chargedResidueLocalRow κ W N 0 1 H)=
      MvPolynomial.C (N.eval w)*chargedPairSpecialize (chargedDoubleDim (n+1)) w H := by
  simp [chargedResidueLocalRow,chargedDoubleSlot,chargedClearedMixed,map_add,map_mul,map_neg,
    chargedPairSpecialize_lift_zero,hW]

theorem chargedClearedMixed_neg {q : ℕ} (i j : Fin (q+1))
    (W N H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedClearedMixed i j W N (-H)= -chargedClearedMixed i j W N H := by
  have h0 (i : Fin (q+1)) : chargedPartial i 0=0 := by simpa using chargedPartial_C i 0
  have hneg (i : Fin (q+1)) : chargedPartial i (-H)= -chargedPartial i H := by
    rw [←zero_sub H,chargedPartial_sub,h0,zero_sub]
  simp only [chargedClearedMixed,hneg]
  ring

/-- Fresh generic point: if actual B tensor vanishes identically, the
paired head component sum is just κW F before any specialization. -/
theorem chargedResidueLocalRow_head_cancel {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (H : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ) :
    chargedResidueLocalRow κ W N 0 0 H+
      chargedResidueLocalRow κ W N 0 1 ((MvPolynomial.X (0 : Fin (chargedDoubleDim (n+1)+1+1)) : MvPolynomial (Fin (chargedDoubleDim (n+1)+1+1)) ℂ)*H)=
      MvPolynomial.C κ*chargedLiftRow (0 : Fin (chargedDoubleDim (n+1)+1+1)) W*H := by
  have hslot : (chargedDoubleSlot (n+2) 0 0 : Fin (chargedDoubleDim (n+1)+1+1)) = (0 : Fin (chargedDoubleDim (n+1)+1+1)) := rfl
  simp only [chargedResidueLocalRow,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false,if_true,hslot]
  rw [neg_mul,chargedClearedMixed_neg]
  ring

end FQHEResearch
