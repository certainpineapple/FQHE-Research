import FQHEResearch.JainJK02LiteralColumns
import FQHEResearch.JainJK02FullSweepRead

open scoped BigOperators
open Equiv Perm
namespace FQHEResearch.JainJK02DeterminantRead
open JainJK02LiteralColumns JainJK02FullSweepRead JainJK02MarkerRead
open JainJK02FullRowRebase JainJK02RebaseSequence
open JainA02ActualSingletRows JainA02OperatorDeterminant JainA02RelativeIdeal
open JainActualDifferentialProjection JainOrderedParticle

variable {t : ℕ}

noncomputable def normalizedOperator (q : ℕ) : Row t→Row t→Op (P (2*t+1)) :=
  rebase (fullRebase (fluxM t q+2) (q:ℂ) t) (physicalRow (fluxM t q))

noncomputable def Acol (σ : Equiv.Perm (Row t)) (i : Fin (2*t+2)) : Polynomial ℂ :=
  ordinaryCol (σ (particleAt (n:=t+1) i))

noncomputable def Bcol (q : ℕ) (σ : Equiv.Perm (Row t)) (i : Fin (2*t+2)) : Polynomial ℂ :=
  derivativeCol q (σ (particleAt (n:=t+1) i))

theorem normalizedSweep (q : ℕ) (hq : 0<q) (σ : Equiv.Perm (Row t))
    (l : List (Row t)) (F : P (2*t+1)) :
    sweep (fun c=>normalizedOperator q (σ c) c) l F =
      orderedFirstOrder (Acol σ) (Bcol q σ) (l.map particleIndex) F := by
  induction l generalizing F with
  | nil=>rfl
  | cons c l ih=>
    rw [sweep,ih]
    change normalizedOperator q (σ c) c
      (chargedQPSecondRowsApply (q:=2*t+1) (Acol σ) (Bcol q σ) (fun _=>0) id (l.map (particleIndex (n:=t+1))) F)=_
    unfold normalizedOperator
    rw [rebased_row_literal q hq]
    change _=chargedSecondRowAt (q:=2*t+1) (particleIndex c) (Acol σ (particleIndex c)) (Bcol q σ (particleIndex c)) 0 _
    rw [chargedSecondRowAt_zero_C]
    simp only [Acol,Bcol,particleAt_index]

/-- The signed determinant itself is now a finite sum of exact
all-marker coefficients, evaluated at arbitrary electron
coordinates. Every column remains in its original position. -/
theorem normalizedDet_read (q : ℕ) (hq : 0<q) (z : Fin (2*t+2)→ℂ) (F : P (2*t+1)) :
    MvPolynomial.eval z (operatorDet (normalizedOperator q) (fullList (t+1)) F)=
      ∑ σ : Equiv.Perm (Row t),((sign σ:ℤ):ℂ)*
        markerRead z (fun i=>(Acol σ i).eval (z i)) (fun i=>(Bcol q σ i).eval (z i)) F := by
  have hl : ((fullList (t+1)).map (particleIndex : Row t→Fin (2*t+2))).Nodup :=
    List.Nodup.map (particleEquiv (t+1)).injective (fullList_nodup _)
  have hf (i : Fin (2*t+2)) :
      i∈(fullList (t+1)).map (particleIndex : Row t→Fin (2*t+2)) := by
    exact List.mem_map.mpr ⟨particleAt (n:=t+1) i,by simp [fullList],particleIndex_at (n:=t+1) i⟩
  unfold operatorDet signedSweep
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [normalizedSweep q hq σ]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,MvPolynomial.eval_C]
  rw [orderedFirstOrder_eval (N:=2*t+1) z (Acol σ) (Bcol q σ)
    ((fullList (t+1)).map (particleIndex : Row t→Fin (2*t+2))) hl hf F]

end FQHEResearch.JainJK02DeterminantRead
