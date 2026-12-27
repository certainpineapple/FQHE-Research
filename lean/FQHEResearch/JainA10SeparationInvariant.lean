import FQHEResearch.JainA10SeparationRows
import FQHEResearch.JainA10SeparationDescent

/-! Rotational stability of the actual determinant span U, and the
result of A10's angular-momentum descent for a local interaction. -/

open MvPolynomial
namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree
open JainA02PhysicalSU2 JainA02PhysicalHilbert JainA01LocalStatistics
open JainA05Closure JainA05LocalRows JainA05LocalOrders JainA05Cutoff

variable {q F p e T : ℕ} {A : Operator q F}

theorem U_quadratic (hp : 1 ≤ p) {f : P q} (hf : f ∈ U q p) :
    vectorField Finset.univ 2 f ∈ U q p := by
  obtain ⟨hs,hr⟩ := (U_iff hp).mp hf
  refine (U_iff hp).mpr ⟨?_,quadratic_span hr⟩
  intro σ
  have hc : ((Equiv.Perm.sign σ : ℤ) : P q)^(p-1) =
      C (((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)) := by rw [map_pow,map_intCast]
  rw [← fullVector_perm,hs σ,hc,vector_C_mul]

/-- Lowering preserves U at every flux, including on the boundary. -/
theorem U_lower (F : ℕ) (hp : 1 ≤ p) {f : P q} (hf : f ∈ U q p) :
    clusterLower F Finset.univ f ∈ U q p := by
  apply (U q p).sub_mem _ (U_quadratic hp hf)
  refine U_symmetric_mul hp hf _ (fun σ => ?_)
  rw [map_mul,rename_C,rename_full_X_sum]

theorem U_invariant (q F : ℕ) (hp : 1 ≤ p) : Invariant F (U q p) :=
  ⟨fun _ hv => U_raise hv, fun _ hv => U_lower F hp hv⟩

theorem U_multiplier (q e : ℕ) (hp : 1 ≤ p) : ClosedUnderMultiplier (U q p) e := by
  intro f hf w
  rw [mul_comm]
  exact U_symmetric_mul hp hf _ (multiplier_symmetric w e)

/-- The conclusion for one local operator after (A.7). In the paper
e = 3p+2. Both sides use the A02 physical flux cap. -/
theorem local_zero (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ha : T+q*((q+1)*e) ≤ F) (hb : (q+1)*((q+1)*e)+2*T ≤ (q+1)*F)
    (hA : Rotational A) (hcut : Truncated Finset.univ T (transport A))
    (ht : DiagonalTests A (U q p) T e) (f : FluxSpace q F) (hf : f.val ∈ U q p) :
    A f = 0 :=
  vanish_of_tests hA (U_invariant q F hp) (U_multiplier q e hp) ht hq ha hb
    (vanish_from_truncated hcut) f hf

end FQHEResearch.JainA10Separation
