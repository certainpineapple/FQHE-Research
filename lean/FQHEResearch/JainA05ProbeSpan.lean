import FQHEResearch.JainA05CoefficientDegree
import FQHEResearch.JainA05RankStabilitySliceLemma
import FQHEResearch.JainA02GlobalSinglet

/-! Paper I, §§11–12. Passing from the eigenvector's coefficients
to all local polynomials in a finite total-degree window. -/

open MvPolynomial
namespace FQHEResearch.JainA05ProbeSpan
open JainA02RelativeIdeal JainA02OriginalEq13 JainA01OriginalHamiltonian
open JainA05RankStability.Exterior JainA05LocalRows JainA05CoefficientDegree
open JainA02GlobalSinglet JainA02HighestWeightDegree JainElectronicGlobalChain

variable {u q k p : ℕ}

theorem native_grade (k p : ℕ) :
    IsHomogeneous (physicalNative k p) ((k+3) * flux k p) := by
  intro d hd
  apply (congrFun Finsupp.degree_eq_weight_one d).symm.trans
  rw [degree_eq_sum]
  exact euler_eigen_degree Finset.univ ((k+3)*flux k p) (physicalNative k p)
    (actual_native_euler (k+2) p (physicalM (k+3) p)) d hd

theorem vanish_grade (hp : 1 ≤ p) (e : Split (N k) u q) (t : ℕ)
    (hn : (p+1)*(q+1)+(t+(q+1)-p*(q+1).choose 2+1)+2 ≤ k+3)
    (D : P q →ₗ[ℂ] ℂ) (hz : ∀ d, D (coefficient e d (physicalNative k p)) = 0) :
    Ugrade q p t ≤ LinearMap.ker D := by
  rw [← physicalNative_slice e hp t hn]
  apply Submodule.span_le.mpr
  rintro _ ⟨d,rfl⟩
  change D (homogeneousComponent t (coefficient e d (physicalNative k p))) = 0
  rw [homogeneousComponent_of_mem (coefficient_homogeneous e d (native_grade k p))]
  split
  · exact hz d
  · exact map_zero D

theorem vanish_window (hp : 1 ≤ p) (e : Split (N k) u q) (L : ℕ)
    (hn : ∀ t ≤ L, (p+1)*(q+1)+(t+(q+1)-p*(q+1).choose 2+1)+2 ≤ k+3)
    (D : P q →ₗ[ℂ] ℂ) (hz : ∀ d, D (coefficient e d (physicalNative k p)) = 0)
    (G : P q) (hG : G ∈ U q p) (hL : G.totalDegree ≤ L) : D G = 0 := by
  rw [← sum_homogeneousComponent G,map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  have hh := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  exact vanish_grade hp e t (hn t (hh.trans hL)) D hz (component_U t hp hG)

end FQHEResearch.JainA05ProbeSpan
