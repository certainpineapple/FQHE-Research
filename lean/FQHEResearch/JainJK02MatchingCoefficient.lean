import FQHEResearch.JainJK02MatchingExponent
import FQHEResearch.JainJK02MarkerRead

open scoped BigOperators
namespace FQHEResearch.JainJK02MatchingCoefficient
open Polynomial JainJK02MatchingExponent JainJK02MatchingSets JainJK02MarkerRead

variable {N : ℕ}

/-- Exact singleton-column polynomial after regrouping all
incident Vandermonde fields. q is retained with its original
positive integer value through the derivative column B/q. -/
noncomputable def vertexPoly (a b s : ℂ) : ℂ[X] :=
  (C a*X+C b)*(1+C s*X)

theorem vertex_expand (a b s : ℂ) :
    vertexPoly a b s=C b+C (a+s*b)*X+C (s*a)*X^2 := by
  unfold vertexPoly
  simp only [map_add,map_mul]
  ring

theorem vertex_coeff0 (a b s : ℂ) : (vertexPoly a b s).coeff 0=b := by
  rw [vertex_expand]
  simp

theorem vertex_coeff1 (a b s : ℂ) : (vertexPoly a b s).coeff 1=a+s*b := by
  rw [vertex_expand]
  simp [Polynomial.coeff_C_mul_X_pow, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

/-- A matching term with all-marker extraction has coefficient
zero at matched vertex factors and coefficient one at unmatched
ones. It includes every edge weight and no hidden factorial. -/
theorem matching_coeff (T : Finset (Fin (N+1)×Fin (N+1)))
    (hT : disjointEndpoints T) (hloop : ∀ e∈T,e.1≠e.2)
    (w : Fin (N+1)×Fin (N+1)→ℂ) (a b s : Fin (N+1)→ℂ) :
    MvPolynomial.coeff (allMarkers N)
      ((∏ e∈T,MvPolynomial.C (w e)*MvPolynomial.X e.1*MvPolynomial.X e.2)*
       ∏ i,chargedLiftRow i (vertexPoly (a i) (b i) (s i))) =
      (∏ e∈T,w e)*
      ∏ i, (if endpointExp T i=1 then b i else a i+s i*b i) := by
  classical
  have hle : endpointExp T≤allMarkers N := by
    intro i
    change endpointExp T i≤1
    exact endpointExp_le_one T hT hloop i
  rw [matching_monomial,MvPolynomial.coeff_monomial_mul',if_pos hle]
  let g : Fin (N+1)→ℂ[X] := fun i=>vertexPoly (a i) (b i) (s i)
  let D := (∑ i,(g i).natDegree)+1
  have hD (i : Fin (N+1)) : (g i).natDegree≤D := by
    have hs : (g i).natDegree ≤ ∑ j : Fin (N+1), (g j).natDegree :=
      Finset.single_le_sum (f:=fun j : Fin (N+1) => (g j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hs.trans (Nat.le_add_right _ _)
  let j : Fin (N+1)→Fin (D+1) := fun i=>⟨1-endpointExp T i,by dsimp [D]; omega⟩
  have hj : chargedExponentVector (fun i=>(j i).val)=allMarkers N-endpointExp T := by
    ext i
    rfl
  rw [← hj]
  change _ * MvPolynomial.coeff (chargedExponentVector (fun i=>(j i).val)) (∏ i,chargedLiftRow i (g i))=_
  rw [chargedQPProductLift_coeff g hD j]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change (vertexPoly (a i) (b i) (s i)).coeff (1-endpointExp T i)=_
  have hi := endpointExp_le_one T hT hloop i
  have hc : endpointExp T i=0 ∨ endpointExp T i=1 := by omega
  rcases hc with h|h
  · simp [h,vertex_coeff1]
  · simp [h,vertex_coeff0]

end FQHEResearch.JainJK02MatchingCoefficient
