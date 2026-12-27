import FQHEResearch.JainA10SeparationLift

/-! Intertwiners on the actual flux space. We never use positivity,
diagonalizability or a basis of the multiplicity space. -/

open MvPolynomial
namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree

abbrev Operator (q F : ℕ) := FluxSpace q F →ₗ[ℂ] FluxSpace q F

variable {q F m : ℕ} {A : Operator q F} {v : FluxSpace q F}

structure Rotational (A : Operator q F) : Prop where
  raise : ∀ v, A (raiseFlux Finset.univ v) = raiseFlux Finset.univ (A v)
  lower : ∀ v, A (lowerFlux Finset.univ v) = lowerFlux Finset.univ (A v)

theorem Rotational.z (hA : Rotational A) (v : FluxSpace q F) :
    A (zFlux Finset.univ v) = zFlux Finset.univ (A v) := by
  have h := (actual_flux_lie (N:=q) (M:=F) Finset.univ).RL
  rw [← h, ← h (A v), map_sub, hA.raise, hA.lower, hA.lower, hA.raise]

theorem Rotational.channel (hA : Rotational A) (hv : Channel m v) :
    Channel m (A v) := by
  constructor
  · rw [← hA.raise, hv.1, map_zero]
  · rw [← hA.z, hv.2, map_smul]

theorem Rotational.descend (hA : Rotational A) (j : ℕ) (v : FluxSpace q F) :
    A (descent (lowerFlux Finset.univ) j v) = descent (lowerFlux Finset.univ) j (A v) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [descent, hA.lower, ih, descent]

theorem Rotational.map_lift (hA : Rotational A) (d : ℕ) (v : FluxSpace q F)
    {g : Polynomial ℂ} (hg : g.natDegree ≤ d) :
    A (lift d v g) = lift d (A v) g := by
  refine by_monomials (A.comp (lift d v)) (lift d (A v)) ?_ g hg
  intro j _
  rw [LinearMap.comp_apply, lift_X, lift_X, map_smul, hA.descend]

/-- Stability of a local subspace, restricted to physical inputs. -/
structure Invariant (F : ℕ) (W : Submodule ℂ (P q)) : Prop where
  raise : ∀ v : FluxSpace q F, v.val ∈ W → (raiseFlux Finset.univ v).val ∈ W
  lower : ∀ v : FluxSpace q F, v.val ∈ W → (lowerFlux Finset.univ v).val ∈ W

variable {W : Submodule ℂ (P q)}

theorem Invariant.z (hW : Invariant F W) (hv : v.val ∈ W) :
    (zFlux Finset.univ v).val ∈ W := by
  rw [← (actual_flux_lie Finset.univ).RL]
  exact W.sub_mem (hW.raise _ (hW.lower v hv)) (hW.lower _ (hW.raise v hv))

theorem Invariant.lift_mem (hW : Invariant F W) (hv : v.val ∈ W) (d : ℕ)
    (g : Polynomial ℂ) : (lift d v g).val ∈ W := by
  rw [g.as_sum_range_C_mul_X_pow, map_sum, Submodule.coe_sum]
  apply W.sum_mem
  intro j hj
  clear hj
  rw [← Polynomial.smul_eq_C_mul, map_smul, lift_X,
    Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower]
  apply W.smul_mem
  apply W.smul_mem
  induction j with
  | zero => exact hv
  | succ j ih => exact hW.lower _ ih

end FQHEResearch.JainA10Separation
