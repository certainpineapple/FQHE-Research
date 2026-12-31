import FQHEResearch.JainJK02CanonicalMatchings
import FQHEResearch.JainJK02IncidenceField
import FQHEResearch.JainJK02MatchingWeight

open scoped BigOperators
namespace FQHEResearch.JainJK02VandermondeRead
open JainJK02CanonicalMatchings JainJK02MarkedVandermonde JainJK02MarkedDifference
open JainJK02Squarefree JainJK02IncidenceField JainJK02MatchingCoefficient
open JainJK02MatchingWeight JainJK02MatchingExponent JainJK02MatchingSets JainJK02MarkerRead
open JainA02PhysicalDelta JainA02Eq14Factors JainA02RelativeIdeal JainA05Detector

variable {N : ℕ}

noncomputable def fieldS (z : Fin (N+1)→ℂ) (i : Fin (N+1)) : ℂ :=
  ∑ j∈(Finset.univ : Finset (Fin (N+1))).erase i,(z i-z j)⁻¹

theorem deltaValue_product (z : Fin (N+1)→ℂ) :
    MvPolynomial.eval z (Delta N)=∏ e:Edge N,(z e.val.2-z e.val.1) := by
  simp [Delta,JainDifferencePrime.difference,map_prod,map_sub]

/-- The ordinary polynomial representative of the marked
shifted Vandermonde times the actual column-selection factor.
Equality is in the marker quotient only; squarefree coefficient
congruence is what will turn it into a physical readout. -/
theorem markerRepresentative (z a b : Fin (N+1)→ℂ) (hz : Function.Injective z) (q : ℕ) :
    Ideal.Quotient.mk (squareIdeal : Ideal (P N))
      ((∏ i,(MvPolynomial.C (a i)*MvPolynomial.X i+MvPolynomial.C (b i)))*shift z ((Delta N)^q))=
    Ideal.Quotient.mk (squareIdeal : Ideal (P N))
      (MvPolynomial.C ((MvPolynomial.eval z (Delta N))^q)*
        (pairExpansion z q * ∏ i,chargedLiftRow i (vertexPoly (a i) (b i) ((q:ℂ)*fieldS z i)))) := by
  rw [map_mul,map_prod]
  conv_lhs => simp only [map_add,map_mul]
  change (∏ i,(scalar (N:=N) (a i)*marker i+scalar (N:=N) (b i)))*markedShift z ((Delta N)^q)=_
  rw [markedDelta_regroup z hz q,pairProduct_eq,deltaValue_product]
  have he : (∏ e:Edge N,scalar (N:=N) (z e.val.2-z e.val.1)^q)=
      scalar (N:=N) ((∏ e:Edge N,(z e.val.2-z e.val.1))^q) := by rw [map_pow,map_prod,Finset.prod_pow]
  rw [he]
  have hi (i : Fin (N+1)) :
      scalar (N:=N) (incidenceSum z i)=scalar (N:=N) (fieldS z i) := by rw [incidenceSum_eq,fieldS]
  simp_rw [hi]
  have hV (i : Fin (N+1)) :
      Ideal.Quotient.mk (squareIdeal : Ideal (P N)) (chargedLiftRow i (vertexPoly (a i) (b i) ((q:ℂ)*fieldS z i)))=
        (scalar (N:=N) (a i)*marker i+scalar (N:=N) (b i))*
          (1+((q:MarkerRing (Fin (N+1)) ℂ)*scalar (N:=N) (fieldS z i))*marker i) := by
    simp only [chargedLiftRow,vertexPoly,Polynomial.eval₂_mul,Polynomial.eval₂_add,
      Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_one,map_mul,map_add,map_one]
    change (scalar (N:=N) (a i)*marker i+scalar (N:=N) (b i))*
      (1+scalar (N:=N) (q:ℂ)*scalar (N:=N) (fieldS z i)*marker i)=_
    rw [map_natCast]
  rw [map_mul,map_mul,map_prod]
  simp_rw [hV]
  rw [Finset.prod_mul_distrib]
  change _=scalar (N:=N) _*(Ideal.Quotient.mk (squareIdeal : Ideal (P N)) (pairExpansion z q) *
    ((∏ i,(scalar (N:=N) (a i)*marker i+scalar (N:=N) (b i)))*
      ∏ i, (1+((q:MarkerRing (Fin (N+1)) ℂ)*scalar (N:=N) (fieldS z i))*marker i)))
  ring

attribute [local instance] Classical.propDecidable

/-- Exact coefficient selection on the shifted physical
Vandermonde at every distinct coordinate tuple. This is the
literal partial-matching expression with A,B/q column factors. -/
theorem markerRead_delta (z a b : Fin (N+1)→ℂ) (hz : Function.Injective z) (q : ℕ) :
    markerRead z a b ((Delta N)^q) =
      (MvPolynomial.eval z (Delta N))^q *
      ∑ T∈(canonicalEdges N).powerset, if disjointEndpoints T then
        (∏ e∈T,edgeWeight z q e)*
          (∏ i,if endpointExp T i=1 then b i else a i+(q:ℂ)*fieldS z i*b i) else 0 := by
  unfold markerRead
  rw [squarefree_coeff_congr (allMarkers N) (by intro i; change 1≤1; omega) _ _
    (markerRepresentative z a b hz q)]
  rw [MvPolynomial.coeff_C_mul]
  unfold pairExpansion
  rw [Finset.sum_mul,MvPolynomial.coeff_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hmem
  by_cases hT : disjointEndpoints T
  · rw [if_pos hT,if_pos hT]
    exact matching_coeff T hT (matching_noLoops T hmem) (edgeWeight z q) a b (fun i=>(q:ℂ)*fieldS z i)
  · rw [if_neg hT,if_neg hT,zero_mul,MvPolynomial.coeff_zero]

/-- Exact q-normalized derivative columns produce the original
matching factor λ=1/q and no hidden q-dependent prefactor. -/
theorem markerRead_delta_normalized (z a b : Fin (N+1)→ℂ) (hz : Function.Injective z)
    (q : ℕ) (hq : 0<q) :
    markerRead z a (fun i=>b i/(q:ℂ)) ((Delta N)^q) =
      (MvPolynomial.eval z (Delta N))^q *
      ∑ T∈(canonicalEdges N).powerset, if disjointEndpoints T then
        (((q:ℂ)⁻¹)^T.card*(∏ e∈T,((z e.2-z e.1)⁻¹)^2))*
          (∏ i,if endpointExp T i=1 then b i else a i+fieldS z i*b i) else 0 := by
  rw [markerRead_delta z a _ hz q]
  congr 1
  apply Finset.sum_congr rfl
  intro T hmem
  by_cases hT : disjointEndpoints T
  · rw [if_pos hT,if_pos hT]
    exact matching_weight T hT (matching_noLoops T hmem) (q:ℂ)
      (by exact_mod_cast hq.ne') (fun e=>((z e.2-z e.1)⁻¹)^2) a b (fieldS z)
  · rw [if_neg hT,if_neg hT]

end FQHEResearch.JainJK02VandermondeRead
