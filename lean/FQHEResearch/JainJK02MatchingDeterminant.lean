import FQHEResearch.JainJK02DeterminantRead
import FQHEResearch.JainJK02VandermondeRead
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped BigOperators
open Matrix Equiv Perm
namespace FQHEResearch.JainJK02MatchingDeterminant
attribute [local instance] Classical.propDecidable
open Polynomial JainJK02LiteralColumns JainJK02DeterminantRead JainJK02VandermondeRead
open JainJK02CanonicalMatchings JainJK02MatchingExponent JainJK02MatchingSets
open JainA02ActualSingletRows JainA02OperatorDeterminant JainA02RelativeIdeal
open JainA02PhysicalDelta JainActualDifferentialProjection JainOrderedParticle

variable {t : ℕ}

noncomputable def rawDerivativeCol (r : Row t) : ℂ[X] :=
  if r.2 then if r.1=Fin.last t then -X^(t+1) else 0
  else X^r.1.val

theorem derivativeCol_eq (q : ℕ) (r : Row t) :
    derivativeCol q r=C ((q:ℂ)⁻¹)*rawDerivativeCol r := by
  unfold derivativeCol rawDerivativeCol
  split_ifs <;> simp

/-- Literal matching matrix on the actual labelled column order. -/
noncomputable def matchingMatrix (z : Fin (2*t+2)→ℂ)
    (T : Finset (Fin (2*t+2)×Fin (2*t+2))) : Matrix (Row t) (Row t) ℂ :=
  fun r c=>
    let i:=particleIndex c
    let A:=(ordinaryCol r).eval (z i)
    let B:=(rawDerivativeCol r).eval (z i)
    if endpointExp T i=1 then B else A+fieldS z i*B

noncomputable def matchingSum (lam : ℂ) (z : Fin (2*t+2)→ℂ) : ℂ :=
  ∑ T∈(canonicalEdges (2*t+1)).powerset, if disjointEndpoints T then
    lam^T.card*(∏ e∈T,((z e.2-z e.1)⁻¹)^2)*(matchingMatrix z T).det else 0

theorem permutation_product (z : Fin (2*t+2)→ℂ)
    (T : Finset (Fin (2*t+2)×Fin (2*t+2))) (σ : Perm (Row t)) :
    (∏ i : Fin (2*t+2), if endpointExp T i=1 then
      (rawDerivativeCol (σ (particleAt i))).eval (z i)
      else (ordinaryCol (σ (particleAt i))).eval (z i)+
        fieldS z i*(rawDerivativeCol (σ (particleAt i))).eval (z i)) =
      ∏ c : Row t, matchingMatrix z T (σ c) c := by
  let g (i : Fin (2*t+2)) : ℂ := if endpointExp T i=1 then
    (rawDerivativeCol (σ (particleAt (n:=t+1) i))).eval (z i)
    else (ordinaryCol (σ (particleAt (n:=t+1) i))).eval (z i)+
      fieldS z i*(rawDerivativeCol (σ (particleAt (n:=t+1) i))).eval (z i)
  change (∏ i,g i) = _
  calc
    (∏ i,g i) = ∏ c : Row t,g (particleEquiv (t+1) c) :=
      (Equiv.prod_comp (particleEquiv (t+1)) g).symm
    _ = ∏ c : Row t,matchingMatrix z T (σ c) c := by
      apply Finset.prod_congr rfl
      intro c _
      simp [g,matchingMatrix,particleEquiv,particleAt_index]

/-- Exact entire determinant at a positive integral native q,
with the true original partial-matching sum and no unproven
interchange of limits or particle labels. -/
theorem normalizedDet_matching (z : Fin (2*t+2)→ℂ) (hz : Function.Injective z)
    (q : ℕ) (hq : 0<q) :
    MvPolynomial.eval z (operatorDet (normalizedOperator q) (fullList (t+1))
      ((Delta (2*t+1))^q)) =
      (MvPolynomial.eval z (Delta (2*t+1)))^q*matchingSum ((q:ℂ)⁻¹) z := by
  rw [normalizedDet_read q hq]
  have hB (σ : Perm (Row t)) (i : Fin (2*t+2)) :
      (Bcol q σ i).eval (z i)=(rawDerivativeCol (σ (particleAt i))).eval (z i)/(q:ℂ) := by
    unfold Bcol
    rw [derivativeCol_eq,eval_mul,eval_C,div_eq_mul_inv,mul_comm]
  simp_rw [hB,markerRead_delta_normalized _ _ _ hz q hq]
  unfold matchingSum
  simp only [Acol]
  conv_rhs => rw [Finset.mul_sum]
  have he : (∑ σ : Perm (Row t),((sign σ:ℤ):ℂ)*
      ((MvPolynomial.eval z (Delta (2*t+1)))^q *
        ∑ T∈(canonicalEdges (2*t+1)).powerset, if disjointEndpoints T then
          (((q:ℂ)⁻¹)^T.card*(∏ e∈T,((z e.2-z e.1)⁻¹)^2))*
            (∏ i,if endpointExp T i=1 then (rawDerivativeCol (σ (particleAt i))).eval (z i)
              else (ordinaryCol (σ (particleAt i))).eval (z i)+fieldS z i*(rawDerivativeCol (σ (particleAt i))).eval (z i))
          else 0)) =
      ∑ T∈(canonicalEdges (2*t+1)).powerset, ∑ σ : Perm (Row t),
        ((sign σ:ℤ):ℂ)*((MvPolynomial.eval z (Delta (2*t+1)))^q *
          (if disjointEndpoints T then
            (((q:ℂ)⁻¹)^T.card*(∏ e∈T,((z e.2-z e.1)⁻¹)^2))*
              (∏ i,if endpointExp T i=1 then (rawDerivativeCol (σ (particleAt i))).eval (z i)
                else (ordinaryCol (σ (particleAt i))).eval (z i)+fieldS z i*(rawDerivativeCol (σ (particleAt i))).eval (z i))
            else 0)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hT : disjointEndpoints T
  · simp_rw [if_pos hT,permutation_product z T]
    conv_rhs => rw [Matrix.det_apply,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Units.smul_def,zsmul_eq_mul]
    ring
  · simp [hT]

end FQHEResearch.JainJK02MatchingDeterminant
