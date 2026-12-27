import FQHEResearch.ChargedB01PowerResidueHeadRecurrence
import FQHEResearch.ChargedResidueOneBase

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerResidueInput_one_specialize (power : ℕ) (w : ℂ) (p : MvPolynomial (Fin 1) ℂ) :
    chargedPairSpecialize 0 w (chargedPowerResidueInput power p)=chargedResidueHeadSpecialize 0 w p := by
  simp only [chargedPowerResidueInput,chargedVandermonde_one,one_mul,map_one,one_pow,mul_one]
  have he := chargedDouble_head_embedding 0 w 0 p
  rw [chargedDoubleSlot_zero_empty,MvPolynomial.rename_id] at he
  exact he

theorem chargedPowerResidueProjection_one_expand (power : ℕ) (κ c₀ : ℂ) (W N : ℂ[X])
    (R : (Fin 1→Fin 2)→MvPolynomial (Fin 1) ℂ) :
    chargedPowerClearedResidueProjection power κ c₀ W N R =
      MvPolynomial.rename (chargedDoubleDiag 1)
        (chargedPowerResidueLocalRow κ c₀ W N 0 0 (chargedPowerResidueInput power (R (Fin.cons 0 Fin.elim0)))+
         chargedPowerResidueLocalRow κ c₀ W N 0 1 (chargedPowerResidueInput power (R (Fin.cons 1 Fin.elim0)))) := by
  classical
  unfold chargedPowerClearedResidueProjection
  rw [chargedResidueComponent_sum]
  have hu (u : Fin 0→Fin 2) : u=Fin.elim0 := by funext i; exact Fin.elim0 i
  simp only [hu]
  simp [List.finRange_succ_eq_map,chargedPowerResidueRows,←map_add]

private theorem chargedPowerResidueLocalRow_pole0_any (κ c₀ w : ℂ) (W N : ℂ[X])
    (hW : W.eval w=0) (H : MvPolynomial (Fin 2) ℂ) :
    chargedPairSpecialize (chargedDoubleDim 0) w (chargedPowerResidueLocalRow κ c₀ W N (0 : Fin 1) 0 H) =
    -MvPolynomial.C (w*N.eval w)*chargedPairSpecialize (chargedDoubleDim 0) w H := by
  simp [chargedPowerResidueLocalRow,chargedDoubleSlot,chargedDoubleDim,chargedPowerClearedMixed,map_add,map_mul,map_neg,
    chargedPairSpecialize_C,chargedPairSpecialize_X_zero,chargedPairSpecialize_lift_zero,hW] <;> ring

private theorem chargedPowerResidueLocalRow_pole1_any (κ c₀ w : ℂ) (W N : ℂ[X])
    (hW : W.eval w=0) (H : MvPolynomial (Fin 2) ℂ) :
    chargedPairSpecialize (chargedDoubleDim 0) w (chargedPowerResidueLocalRow κ c₀ W N (0 : Fin 1) 1 H) =
    MvPolynomial.C (N.eval w)*chargedPairSpecialize (chargedDoubleDim 0) w H := by
  simp [chargedPowerResidueLocalRow,chargedDoubleSlot,chargedDoubleDim,chargedPowerClearedMixed,map_add,map_mul,map_neg,
    chargedPairSpecialize_lift_zero,hW] <;> ring

private theorem chargedPowerResidueLocalRow_head_cancel_any (κ c₀ : ℂ) (W N : ℂ[X])
    (H : MvPolynomial (Fin 2) ℂ) :
    chargedPowerResidueLocalRow κ c₀ W N (0 : Fin 1) 0 H+
      chargedPowerResidueLocalRow κ c₀ W N (0 : Fin 1) 1 ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)*H)=
    MvPolynomial.C κ*chargedLiftRow (0 : Fin 2) W*H := by
  have hslot : (chargedDoubleSlot 1 0 0 : Fin 2) = (0 : Fin 2) := rfl
  simp only [chargedPowerResidueLocalRow,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false,if_true,hslot]
  rw [neg_mul,chargedPowerClearedMixed_neg]
  ring
  let A : MvPolynomial (Fin 2) ℂ := chargedLiftRow (0 : Fin 2) W
  let K : MvPolynomial (Fin 2) ℂ := MvPolynomial.C κ
  exact (mul_assoc K A H).trans (mul_comm K (A*H))

theorem chargedPowerResidueProjection_one_pole (power : ℕ) (κ c₀ w : ℂ) (W N : ℂ[X]) (hW : W.eval w=0)
    (R : (Fin 1→Fin 2)→MvPolynomial (Fin 1) ℂ) :
    chargedResidueHeadSpecialize 0 w (chargedPowerClearedResidueProjection power κ c₀ W N R)=
      MvPolynomial.C (N.eval w)*chargedResidueHeadB R w Fin.elim0 := by
  rw [chargedPowerResidueProjection_one_expand,chargedHeadSpecialize_diag,map_add,
    chargedPowerResidueLocalRow_pole0_any κ c₀ w W N hW,
    chargedPowerResidueLocalRow_pole1_any κ c₀ w W N hW]
  simp only [chargedDoubleDim]
  rw [chargedPowerResidueInput_one_specialize,chargedPowerResidueInput_one_specialize,chargedDoubleDiag_zero,MvPolynomial.rename_id]
  simp only [chargedResidueHeadB,chargedResidueHeadF,map_mul,AlgHom.id_apply]
  ring

theorem chargedPowerResidueProjection_one_fresh (power : ℕ) (κ c₀ w : ℂ) (W N : ℂ[X])
    (R : (Fin 1→Fin 2)→MvPolynomial (Fin 1) ℂ)
    (hrel : ∀ ε : Fin 0→Fin 2,R (Fin.cons 1 ε)=MvPolynomial.X 0*R (Fin.cons 0 ε)) :
    chargedResidueHeadSpecialize 0 w (chargedPowerClearedResidueProjection power κ c₀ W N R)=
      MvPolynomial.C (κ*W.eval w)*chargedResidueHeadF R w Fin.elim0 := by
  rw [chargedPowerResidueProjection_one_expand,chargedHeadSpecialize_diag,hrel Fin.elim0,
    chargedPowerResidueInput_headX]
  have hx : (chargedDoubleSlot 1 0 0 : Fin 2)=(0 : Fin 2) := rfl
  rw [hx,chargedPowerResidueLocalRow_head_cancel_any]
  simp only [map_mul,chargedPairSpecialize_C,chargedDoubleSlot,Fin.cases_zero,if_pos rfl,
    chargedPairSpecialize_lift_zero,chargedPowerResidueInput_one_specialize,chargedDoubleDiag_zero,
    MvPolynomial.rename_id]
  simp [chargedResidueHeadF,map_mul]
  <;> simp only [chargedDoubleDim,AlgHom.id_apply,chargedPairSpecialize_C,chargedPowerResidueInput_one_specialize]
  <;> ring

theorem chargedPowerResidueProjection_one_injective (power : ℕ) (κ c₀ : ℂ) (hκ : κ≠0)
    (S : Finset ℂ) (weights : ℂ→ℝ) (hp : ∀ w∈S,0<weights w)
    (r : ℕ) (hc : r+2≤S.card)
    (R : (Fin 1→Fin 2)→MvPolynomial (Fin 1) ℂ)
    (hdeg : chargedResidueBound r R)
    (hzero : chargedPowerClearedResidueProjection power κ c₀ (chargedCenterProduct S)
      (chargedPoleNumerator S weights) R=0) : R=0 := by
  letI : NoZeroDivisors (MvPolynomial (Fin 0) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ 0
  have hB : ∀ w∈S,∀ ε,chargedResidueHeadB R w ε=0 := by
    intro w hw ε
    have hu : ε=Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [hu]
    have hz := congrArg (chargedResidueHeadSpecialize 0 w) hzero
    rw [chargedPowerResidueProjection_one_pole power κ c₀ w _ _
      (chargedCenterProduct_eval_eq_zero S w hw),map_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left
      (MvPolynomial.C_ne_zero.mpr (chargedPoleNumerator_ne_zero_at_center S weights w hw (hp w hw)))
  have hrel := chargedResidue_headB_relation r S R hdeg hc hB
  have hF : ∀ w∉S,∀ ε,chargedResidueHeadF R w ε=0 := by
    intro w hw ε
    have hu : ε=Fin.elim0 := by funext i; exact Fin.elim0 i
    rw [hu]
    have hz := congrArg (chargedResidueHeadSpecialize 0 w) hzero
    rw [chargedPowerResidueProjection_one_fresh power κ c₀ w _ _ R hrel,map_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left (MvPolynomial.C_ne_zero.mpr
      (mul_ne_zero hκ (chargedCenterProduct_eval_ne_zero_off S w hw)))
  exact chargedResidue_headF_finish S R hrel hF

end FQHEResearch
