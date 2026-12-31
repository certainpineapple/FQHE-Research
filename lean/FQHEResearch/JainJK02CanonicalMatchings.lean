import FQHEResearch.JainJK02MarkedVandermonde
import FQHEResearch.JainJK02MatchingSets

open scoped BigOperators
namespace FQHEResearch.JainJK02CanonicalMatchings
attribute [local instance] Classical.propDecidable
open JainJK02MarkedVandermonde JainJK02MarkedDifference JainJK02MatchingSets
open JainJK02Squarefree JainA02Eq14Factors JainA02RelativeIdeal

variable {N : ℕ}

def canonicalEdges (N : ℕ) : Finset (Fin (N+1)×Fin (N+1)) :=
  Finset.univ.filter (fun e=>e.1.val<e.2.val)

theorem mem_canonicalEdges (e : Fin (N+1)×Fin (N+1)) :
    e∈canonicalEdges N ↔ e.1.val<e.2.val := by simp [canonicalEdges]

noncomputable def edgeWeight (z : Fin (N+1)→ℂ) (q : ℕ) (e : Fin (N+1)×Fin (N+1)) : ℂ :=
  (q:ℂ)*((z e.2-z e.1)⁻¹)^2

noncomputable def pairExpansion (z : Fin (N+1)→ℂ) (q : ℕ) : P N :=
  ∑ T∈(canonicalEdges N).powerset, if disjointEndpoints T then
    ∏ e∈T,MvPolynomial.C (edgeWeight z q e)*MvPolynomial.X e.1*MvPolynomial.X e.2
    else 0

/-- The actual product of Vandermonde pair factors in the
marker quotient equals the polynomial representative summing
precisely the original unordered partial matchings. -/
theorem pairProduct_eq (z : Fin (N+1)→ℂ) (q : ℕ) :
    (∏ e:Edge N,pairFactor z q e) =
      Ideal.Quotient.mk squareIdeal (pairExpansion z q) := by
  classical
  have hterm (e : Edge N) : pairFactor z q e =
      1+edgeTerm (marker (K:=ℂ)) (fun f=>scalar (edgeWeight z q f)) e.val := by
    unfold pairFactor edgeTerm edgeWeight
    change _ = 1 + scalar (N:=N) ((q:ℂ)*((z e.val.2-z e.val.1)⁻¹)^2)*marker e.val.1*marker e.val.2
    rw [map_mul,map_pow,map_natCast]
    ring
  simp_rw [hterm]
  rw [← Finset.prod_subtype (p := fun e : Fin (N+1) × Fin (N+1) => e.1.val < e.2.val)
    (canonicalEdges N) mem_canonicalEdges
    (fun e => 1+edgeTerm (marker (K:=ℂ)) (fun f => scalar (edgeWeight z q f)) e)]
  rw [matching_product (marker (K:=ℂ)) _ (fun i=>by simpa only [pow_two] using marker_square (K:=ℂ) i)]
  unfold pairExpansion
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : disjointEndpoints T
  · rw [if_pos h,if_pos h,map_prod]
    apply Finset.prod_congr rfl
    intro e _
    simp only [map_mul,edgeTerm]
    rfl
  · rw [if_neg h,if_neg h,map_zero]

/-- Every chosen edge is a true nonloop edge; no repeated
orientation of an unordered pair is admitted. -/
theorem matching_noLoops (T : Finset (Fin (N+1)×Fin (N+1)))
    (hT : T∈(canonicalEdges N).powerset) :
    ∀ e∈T,e.1≠e.2 := by
  intro e he h
  have hi := (mem_canonicalEdges e).mp ((Finset.mem_powerset.mp hT) he)
  rw [h] at hi
  exact (lt_irrefl _) hi

end FQHEResearch.JainJK02CanonicalMatchings
