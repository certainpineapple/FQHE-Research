import FQHEResearch.JainA02OperatorDetCommutator
import FQHEResearch.JainActualDifferentialProjection
import FQHEResearch.JainUnshiftedProjected

open MvPolynomial
open scoped BigOperators
open Equiv Perm
namespace FQHEResearch.JainA02ActualSingletRows
open FQHEResearch
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02GlobalRaise
open FQHEResearch.JainA02OperatorDeterminant
open FQHEResearch.JainA02OperatorDetCommutator
open FQHEResearch.JainActualPartial
open FQHEResearch.JainOrderedParticle

abbrev Row (t : ℕ) := Fin (t+1)×Bool

private theorem scalar_row_ring {R : Type*} [CommRing R] (M x a f b : R) (j : ℕ) :
    M*x^j*(a*f)-x*(a*b)=a*(M*x^j*f-x*b) := by ring

set_option maxHeartbeats 600000 in
noncomputable def physicalRow {t : ℕ} (M : ℂ) (r c : Row t) : Op (P (2*t+1)) where
  toFun f:=if r.2 then rowA (particleIndex c) M r.1.val f else rowB (particleIndex c) r.1.val f
  map_add' := by
    intro f g
    unfold rowA rowB
    split <;> simp only [mul_add,chargedPartial_add] <;> ring
  map_smul' := by
    intro a f
    simp only [RingHom.id_apply,Algebra.smul_def]
    change (if r.2 then rowA (particleIndex c) M r.1.val (C a*f) else rowB (particleIndex c) r.1.val (C a*f))=
      C a*(if r.2 then rowA (particleIndex c) M r.1.val f else rowB (particleIndex c) r.1.val f)
    have hb : rowB (particleIndex c) r.1.val (C a*f)=C a*rowB (particleIndex c) r.1.val f := by
      unfold rowB
      have he : (X (particleIndex c):P (2*t+1))^r.1.val*(C a*f)=
          C a*((X (particleIndex c):P (2*t+1))^r.1.val*f) := by ring
      rw [he]
      exact partial_C_mul (N:=2*t+1) (particleIndex c) a ((X (particleIndex c):P (2*t+1))^r.1.val*f)
    split
    · unfold rowA
      rw [hb]
      let x : P (2*t+1) := X (particleIndex c)
      let b : P (2*t+1) := rowB (particleIndex c) r.1.val f
      change C (M+1)*x^r.1.val*(C a*f)-x*(C a*b)=
        C a*(C (M+1)*x^r.1.val*f-x*b)
      exact scalar_row_ring (R:=P (2*t+1)) (C (M+1)) x (C a) f b r.1.val
    · exact hb

set_option maxHeartbeats 600000 in
noncomputable def raisingOp (N : ℕ) : Op (P N) where
  toFun := globalRaise
  map_add' := globalRaise_add
  map_smul' := by
    intro a f
    simp only [RingHom.id_apply,Algebra.smul_def]
    change globalRaise (C a*f)=C a*globalRaise f
    exact globalRaise_C_mul a f

def previousRow {t : ℕ} (r : Row t) : Row t :=
  (⟨r.1.val-1,by have h:=r.1.isLt; omega⟩,r.2)

def lowerSame {t : ℕ} (r : Row t) : Row t := (r.1,false)

noncomputable def replacement {t : ℕ} (M : ℂ) (r c : Row t) : Op (P (2*t+1)) :=
  (r.1.val:ℂ)•physicalRow M (previousRow r) c-
    (if r.2 then 1 else 0 : ℂ)•physicalRow M (lowerSame r) c

/-- Actual projected full shell row commutator, not an
assumed row replacement. The lower same-j row occurs only
for upper rows, and the predecessor coefficient is zero
at the endpoint. -/
theorem physical_commutator {t : ℕ} (M : ℂ) (r c : Row t) (f : P (2*t+1)) :
    raisingOp _ (physicalRow M r c f)=
      physicalRow M r c (raisingOp _ f)+replacement M r c f := by
  rcases r with ⟨j,b⟩
  cases b
  · change globalRaise (rowB (particleIndex c) j.val f)=_
    rw [globalRaise_rowB]
    simp [physicalRow,replacement,raisingOp,previousRow,lowerSame,Algebra.smul_def] <;> ring
  · change globalRaise (rowA (particleIndex c) M j.val f)=_
    rw [globalRaise_rowA]
    simp [physicalRow,replacement,raisingOp,previousRow,lowerSame,Algebra.smul_def] <;> ring

theorem previous_ne {t : ℕ} (r : Row t) (h : 0<r.1.val) : previousRow r≠r := by
  intro he
  have hc:=congrArg (fun r : Row t=>r.1.val) he
  change r.1.val-1=r.1.val at hc
  omega

theorem lower_ne {t : ℕ} (r : Row t) (h : r.2=true) : lowerSame r≠r := by
  intro he
  have hc:=congrArg Prod.snd he
  change false=r.2 at hc
  rw [h] at hc
  contradiction

/-- Replacing one row by another physical row makes the
operator determinant vanish via exact row-sign pairing. -/
theorem replace_by_other_zero {t : ℕ} (M : ℂ) (l : List (Row t)) (r s : Row t) (h : s≠r)
    (v : P (2*t+1)) :
    operatorDet (Function.update (physicalRow M) r (physicalRow M s)) l v=0 := by
  apply duplicate_rows_zero _ _ _ r s (Ne.symm h)
  rw [Function.update_self,Function.update_noteq h]

theorem replacement_determinant_zero {t : ℕ} (M : ℂ) (l : List (Row t)) (hl : l.Nodup)
    (hfull : ∀ i : Row t,i∈l) (r : Row t) (v : P (2*t+1)) :
    operatorDet (Function.update (physicalRow M) r (replacement M r)) l v=0 := by
  have hr : replacement M r=fun i=>(r.1.val:ℂ)•physicalRow M (previousRow r) i+
      (-(if r.2 then 1 else 0) : ℂ)•physicalRow M (lowerSame r) i := by
    funext i
    unfold replacement
    simp only [Pi.sub_apply,Pi.smul_apply,sub_eq_add_neg]
    congr 1
    exact (neg_smul (if r.2 then (1:ℂ) else 0) (physicalRow M (lowerSame r) i)).symm
  rw [hr,operatorDet_row_linear _ _ hl hfull]
  have ha : (r.1.val:ℂ)•operatorDet (Function.update (physicalRow M) r (physicalRow M (previousRow r))) l v=0 := by
    by_cases h : 0<r.1.val
    · rw [replace_by_other_zero M l r _ (previous_ne r h),smul_zero]
    · have hz : r.1.val=0:=by omega
      rw [hz,Nat.cast_zero,zero_smul]
  have hb : (-(if r.2 then 1 else 0) : ℂ)•operatorDet
      (Function.update (physicalRow M) r (physicalRow M (lowerSame r))) l v=0 := by
    by_cases h : r.2=true
    · rw [replace_by_other_zero M l r _ (lower_ne r h),smul_zero]
    · simp [h]
  rw [ha,hb,add_zero]

/-- Actual filled-shell determinant preserves the singlet
raising condition of its common Vandermonde input. -/
theorem physical_operatorDet_raising_zero {t : ℕ} (M : ℂ) (l : List (Row t)) (hl : l.Nodup)
    (hfull : ∀ i : Row t,i∈l) (v : P (2*t+1)) (hv : globalRaise v=0) :
    globalRaise (operatorDet (physicalRow M) l v)=0 := by
  change raisingOp _ (operatorDet (physicalRow M) l v)=0
  rw [operatorDet_commutator _ _ _ _ hl hfull (physical_commutator M)]
  change operatorDet (physicalRow M) l (globalRaise v)+_ =0
  rw [hv]
  have h0 : operatorDet (physicalRow M) l 0=0 := by
    unfold operatorDet signedSweep
    apply Finset.sum_eq_zero
    intro σ _
    have hz (L : List (Row t)) : sweep (fun i=>physicalRow M (σ i) i) L 0=0 := by
      induction L with | nil=>rfl | cons i L ih=>rw [sweep,ih,map_zero]
    rw [hz,smul_zero]
  rw [h0,zero_add]
  exact Finset.sum_eq_zero (fun r _=>replacement_determinant_zero M l hl hfull r v)

end FQHEResearch.JainA02ActualSingletRows
