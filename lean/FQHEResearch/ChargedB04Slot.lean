import FQHEResearch.ChargedB04LowRotation
import FQHEResearch.JainA02FluxOperators

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

abbrev Poly (q : ℕ) := MvPolynomial (Fin (q+1)) ℂ

variable {q : ℕ}

noncomputable def slot (i : Fin (q+1)) (d : Row) : Poly q →ₗ[ℂ] Poly q where
  toFun := chargedSecondRowAt i d.1 d.2.1 d.2.2
  map_add' := chargedSecondRowAt_add _ _ _ _
  map_smul' c F := by
    simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
      chargedSecondRowAt_Cmul i d.1 d.2.1 d.2.2 c F

theorem slot_apply (i : Fin (q+1)) (d : Row) (F : Poly q) :
    slot i d F = chargedSecondRowAt i d.1 d.2.1 d.2.2 F := rfl

theorem slot_add (i : Fin (q+1)) (d e : Row) (F : Poly q) :
    slot i (d+e) F = slot i d F + slot i e F := by
  simp only [slot_apply,Prod.fst_add,Prod.snd_add,chargedSecondRowAt,chargedRowAt,chargedLiftRow_add]
  ring

theorem slot_smul (i : Fin (q+1)) (c : ℂ) (d : Row) (F : Poly q) :
    slot i (c • d) F = c • slot i d F := by
  simp only [slot_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_C_mul,chargedSecondRowAt,
    chargedRowAt,chargedLiftRow_mul,chargedLiftRow_C,MvPolynomial.smul_eq_C_mul]
  ring

noncomputable def axisRow (a : Axis) (N : ℕ) : Row :=
  match a with
  | .up => (0,1,0)
  | .down => (C (N:ℂ)*X,-X^2,0)

theorem slot_up (N : ℕ) (i : Fin (q+1)) (F : Poly q) :
    slot i (axisRow .up N) F = chargedPartial i F := by
  simp [slot_apply,axisRow,chargedSecondRowAt_zero_C,chargedRowAt,chargedLiftRow]

theorem slot_down (N : ℕ) (i : Fin (q+1)) (F : Poly q) :
    slot i (axisRow .down N) F =
      MvPolynomial.C (N:ℂ) * MvPolynomial.X i * F - MvPolynomial.X i ^ 2 * chargedPartial i F := by
  simp [slot_apply,axisRow,chargedSecondRowAt_zero_C,chargedRowAt,chargedLiftRow,sub_eq_add_neg]

/-- The one-slot intertwining identity on arbitrary multivariate
polynomials, with no degree restriction or assumption on spectators. -/
theorem slot_comm (a : Axis) (i : Fin (q+1)) (P m : ℕ) (d : Row) (F : Poly q) :
    slot i (axisRow a (P+m)) (slot i d F) =
      slot i (rotate a P m d) F + slot i d (slot i (axisRow a P) F) := by
  cases a with
  | up =>
    rw [slot_up,slot_up]
    simp only [slot_apply,rotate,chargedSecondRowAt,chargedRowAt,chargedPartial_add,
      chargedPartial_mul,chargedPartial_lift_same]
    ring
  | down =>
    rw [slot_down,slot_down]
    simp only [slot_apply,rotate,orbit,chargedSecondRowAt,chargedRowAt,chargedLiftRow_sub,
      chargedLiftRow_mul,chargedLiftRow_C,chargedLiftRow_X,chargedLiftRow_Xpow,
      chargedPartial_add,chargedPartial_sub,chargedPartial_mul,chargedPartial_lift_same,
      chargedPartial_C,chargedB01Partial_natCast,chargedPartial_Xpow,chargedPartial_X,if_true,zero_mul,mul_zero,
      zero_add,add_zero,one_mul,mul_one]
    norm_num [chargedPartial_C,map_ofNat,chargedPartial_X]
    ring

noncomputable def electron (a : Axis) (N : ℕ) : Poly q →ₗ[ℂ] Poly q :=
  ∑ i : Fin (q+1), slot i (axisRow a N)

theorem electron_apply (a : Axis) (N : ℕ) (F : Poly q) :
    electron a N F = ∑ i, slot i (axisRow a N) F := by
  rw [electron,LinearMap.sum_apply]

open JainA02FluxOperators JainA02PhysicalSU2 JainA02RelativeIdeal

theorem electron_up (N : ℕ) :
    electron .up N = (raiseLinear (N:=q) Finset.univ) := by
  apply LinearMap.ext
  intro F
  rw [electron_apply]
  change (∑ i, slot i (axisRow .up N) F) = vectorField Finset.univ 0 F
  simp only [slot_up,vectorField,pow_zero,one_mul]

theorem electron_down (N : ℕ) :
    electron .down N = (lowerLinear (N:=q) N Finset.univ) := by
  apply LinearMap.ext
  intro F
  rw [electron_apply]
  change (∑ i, slot i (axisRow .down N) F) = clusterLower N Finset.univ F
  simp only [slot_down,clusterLower,fluxMultiplier,vectorField,Finset.mul_sum,Finset.sum_mul,
    Finset.sum_sub_distrib]

end FQHEResearch.SingleQP
