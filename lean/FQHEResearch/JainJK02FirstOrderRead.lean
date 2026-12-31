import FQHEResearch.JainJK02MarkerRead
import FQHEResearch.ChargedB02QPFluxProductAction

open scoped BigOperators
namespace FQHEResearch.JainJK02FirstOrderRead
open Polynomial JainA02RelativeIdeal JainJK02MarkerRead

variable {N : ℕ}

noncomputable def firstOrderSweep (A B : Fin (N+1)→ℂ[X]) : P N→ₗ[ℂ]P N :=
  chargedQPSecondRowsLinear A B (fun _=>0) id (List.finRange (N+1))

theorem eval_lift (z : Fin (N+1)→ℂ) (i : Fin (N+1)) (f : ℂ[X]) :
    MvPolynomial.eval z (chargedLiftRow i f)=f.eval (z i) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg=>
    simp only [chargedLiftRow,Polynomial.eval₂_add,map_add,Polynomial.eval_add] at hf hg ⊢
    rw [hf,hg]
  | monomial d c=>simp [chargedLiftRow,Polynomial.eval₂_monomial]

theorem firstOrderSweep_eval_product (z : Fin (N+1)→ℂ) (A B p : Fin (N+1)→ℂ[X]) :
    MvPolynomial.eval z (firstOrderSweep A B (∏ i,chargedLiftRow i (p i)))=
      ∏ i,((A i).eval (z i)*(p i).eval (z i)+(B i).eval (z i)*(p i).derivative.eval (z i)) := by
  change MvPolynomial.eval z (chargedQPSecondRowsApply A B (fun _=>0) id (List.finRange (N+1))
    (∏ i,chargedLiftRow i (p i)))=_
  rw [chargedQPSecondRowsApply_lifts _ _ _ _ _ (List.nodup_finRange _),map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [eval_lift,chargedQPRowAction,List.mem_finRange]

/-- Exact arbitrary input polynomial, reducing by the genuine
linearity and finite monomial basis of the projected electronic
space. The marker coefficient is not restricted to Vandermonde
or to any special particle occupation. -/
theorem firstOrderSweep_eval (z : Fin (N+1)→ℂ) (A B : Fin (N+1)→ℂ[X]) (F : P N) :
    MvPolynomial.eval z (firstOrderSweep A B F)=
      markerRead z (fun i=>(A i).eval (z i)) (fun i=>(B i).eval (z i)) F := by
  induction F using MvPolynomial.induction_on' with
  | add F G hF hG =>
    rw [map_add,map_add,hF,hG,markerRead_add]
  | monomial d c =>
    rw [JainK02Sweep.product_monomial d c, map_smul]
    change MvPolynomial.eval z (c•firstOrderSweep A B (JainK02Sweep.product (fun i=>X^(d i))))=
      markerRead z _ _ (c•JainK02Sweep.product (fun i=>X^(d i)))
    simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,MvPolynomial.eval_C,markerRead_C_mul]
    unfold JainK02Sweep.product
    rw [firstOrderSweep_eval_product,markerRead_product]

end FQHEResearch.JainJK02FirstOrderRead
