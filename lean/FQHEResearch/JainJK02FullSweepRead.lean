import FQHEResearch.JainJK02FirstOrderRead

open scoped BigOperators
namespace FQHEResearch.JainJK02FullSweepRead
open Polynomial JainA02RelativeIdeal JainJK02MarkerRead JainJK02FirstOrderRead

variable {N : ℕ}

noncomputable def orderedFirstOrder (A B : Fin (N+1)→ℂ[X]) (l : List (Fin (N+1))) : P N→ₗ[ℂ]P N :=
  chargedQPSecondRowsLinear A B (fun _=>0) id l

/-- Arbitrary complete ordered list, not a selected coordinate
ordering; every coordinate must appear exactly once. -/
theorem orderedFirstOrder_eval_product (z : Fin (N+1)→ℂ) (A B p : Fin (N+1)→ℂ[X])
    (l : List (Fin (N+1))) (hl : l.Nodup) (hf : ∀ i,i∈l) :
    MvPolynomial.eval z (orderedFirstOrder A B l (∏ i,chargedLiftRow i (p i)))=
      ∏ i,((A i).eval (z i)*(p i).eval (z i)+(B i).eval (z i)*(p i).derivative.eval (z i)) := by
  change MvPolynomial.eval z (chargedQPSecondRowsApply A B (fun _=>0) id l
    (∏ i,chargedLiftRow i (p i)))=_
  rw [chargedQPSecondRowsApply_lifts _ _ _ _ _ hl,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp [eval_lift,chargedQPRowAction,hf i]

theorem orderedFirstOrder_eval (z : Fin (N+1)→ℂ) (A B : Fin (N+1)→ℂ[X])
    (l : List (Fin (N+1))) (hl : l.Nodup) (hf : ∀ i,i∈l) (F : P N) :
    MvPolynomial.eval z (orderedFirstOrder A B l F)=
      markerRead z (fun i=>(A i).eval (z i)) (fun i=>(B i).eval (z i)) F := by
  induction F using MvPolynomial.induction_on' with
  | add F G hF hG=>
    rw [map_add,map_add,hF,hG,markerRead_add]
  | monomial d c=>
    rw [JainK02Sweep.product_monomial d c,map_smul]
    change MvPolynomial.eval z (c•orderedFirstOrder A B l (JainK02Sweep.product (fun i=>X^(d i))))=
      markerRead z _ _ (c•JainK02Sweep.product (fun i=>X^(d i)))
    simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,MvPolynomial.eval_C,markerRead_C_mul]
    unfold JainK02Sweep.product
    rw [orderedFirstOrder_eval_product _ _ _ _ l hl hf,markerRead_product]

end FQHEResearch.JainJK02FullSweepRead
