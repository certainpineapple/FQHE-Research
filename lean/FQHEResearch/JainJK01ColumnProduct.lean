import FQHEResearch.JainJK01Columns
import FQHEResearch.JainA06Grade

open scoped BigOperators
namespace FQHEResearch.JainJK01ColumnProduct
open MvPolynomial Matrix Equiv
open JainA02RelativeIdeal JainA02Eq14Factors JainA02PhysicalDelta JainA06 JainA02DeltaRelativeMinimum
open JainJK02MatchingDeterminant JainJK02VandermondeRead JainJK02DeterminantRead
open JainJK02RebaseSequence JainJK02LiteralColumns JainJK02FullRowRebase
open JainA02ActualSingletRows JainA02OperatorDeterminant JainOrderedParticle
open JainJK01Columns

variable {N : ℕ}

private theorem product_upper_edges (f : Fin (N+1)→Fin (N+1)→ℂ) :
    (∏ i : Fin (N+1),∏ j : Fin (N+1),if i < j then f i j else 1)=
      ∏ e : Edge N,f e.val.1 e.val.2 := by
  classical
  calc
    _ = ∏ e : Fin (N+1)×Fin (N+1),if e.1<e.2 then f e.1 e.2 else 1 :=
      (Fintype.prod_prod_type (fun e : Fin (N+1)×Fin (N+1)=>if e.1<e.2 then f e.1 e.2 else 1)).symm
    _ = _ := by
      rw [← Finset.prod_filter]
      exact Finset.prod_subtype (p:=fun e : Fin (N+1)×Fin (N+1)=>e.1.val<e.2.val)
        _ (by intro e; simp) (fun e=>f e.1 e.2)

theorem column_jastrow_product (z : Fin (N+1)→ℂ) :
    (∏ i,MvPolynomial.eval z (columnJ i))=
      (-1:ℂ)^((N+1).choose 2)*(MvPolynomial.eval z (Delta N))^2 := by
  classical
  have he (i : Fin (N+1)) :
      MvPolynomial.eval z (columnJ i)=
      ∏ j : Fin (N+1),if i≠j then z j-z i else 1 := by
    unfold columnJ
    simp only [map_prod,map_sub,eval_X]
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp [ne_comm]
  simp_rw [he]
  have hsplit (i j : Fin (N+1)) :
      (if i≠j then z j-z i else 1)=
        (if i < j then z j-z i else 1)*(if j < i then z j-z i else 1) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.ne,not_lt_of_ge h.le]
    · simp
    · simp [h,h.ne.symm,not_lt_of_ge h.le]
  simp_rw [hsplit,Finset.prod_mul_distrib]
  rw [product_upper_edges]
  have hrev : (∏ i : Fin (N+1),∏ j : Fin (N+1),if j < i then z j-z i else 1)=
      ∏ e : Edge N,(z e.val.1-z e.val.2) := by
    rw [Finset.prod_comm]
    exact product_upper_edges (fun i j=>z i-z j)
  rw [hrev,deltaValue_product]
  have hneg (e : Edge N) : z e.val.1-z e.val.2=(-1)*(z e.val.2-z e.val.1) := by ring
  simp_rw [hneg]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  have hc : Fintype.card (Edge N)=(N+1).choose 2 := by
    simpa using internal_edge_card (Finset.univ : Finset (Fin (N+1)))
  rw [hc]
  ring

variable {t : ℕ}

/-- Evaluate the normalized physical columnwise JK determinant.
There is exactly one J_i^q input per column, so no derivative
from another column can act on that factor. -/
noncomputable def normalizedJKDet (q : ℕ) : P (2*t+1) :=
  Matrix.det ((fun r c : Row t=>normalizedOperator q r c ((columnJ (particleIndex c))^q)) :
    Matrix (Row t) (Row t) (P (2*t+1)))

theorem normalized_jk_det_eval (z : Fin (2*t+2)→ℂ) (hz : Function.Injective z)
    (q : ℕ) (hq : 0<q) :
    MvPolynomial.eval z (normalizedJKDet (t:=t) q)=
      (-1:ℂ)^(q*((2*t+2).choose 2))*(MvPolynomial.eval z (Delta (2*t+1)))^(2*q)*matchingSum 0 z := by
  unfold normalizedJKDet
  rw [RingHom.map_det]
  have hM : ((fun r c : Row t=>MvPolynomial.eval z
      (normalizedOperator q r c ((columnJ (particleIndex c))^q))) : Matrix (Row t) (Row t) ℂ) =
      matchingMatrix z ∅ * Matrix.diagonal (fun c : Row t=>
        (MvPolynomial.eval z (columnJ (particleIndex c)))^q) := by
    ext r c
    rw [Matrix.mul_diagonal,normalized_column_j_eval z hz q hq]
  change Matrix.det ((fun r c : Row t=>MvPolynomial.eval z
    (normalizedOperator q r c ((columnJ (particleIndex c))^q))) : Matrix (Row t) (Row t) ℂ)=_
  rw [hM,Matrix.det_mul,Matrix.det_diagonal,← matching_empty_general]
  have hprod : (∏ c : Row t,(MvPolynomial.eval z (columnJ (particleIndex c)))^q)=
      ((∏ i : Fin (2*t+2),MvPolynomial.eval z (columnJ i))^q) := by
    rw [← Finset.prod_pow]
    exact Equiv.prod_comp (particleEquiv (t+1))
      (fun i : Fin (2*t+2) => (MvPolynomial.eval z (columnJ i))^q)
  rw [hprod,column_jastrow_product,mul_pow,← pow_mul,← pow_mul]
  rw [Nat.mul_comm ((2*t+2).choose 2) q]
  ring

end FQHEResearch.JainJK01ColumnProduct
