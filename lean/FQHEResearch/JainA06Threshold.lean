import FQHEResearch.JainA06SixWitness

/-! §13. Exact fluxes at which the local directions are present.
A negative spin is impossible by adjointness of the two ladders. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA01HighestProjection JainA02PhysicalDelta

variable {k M p : ℕ}

theorem peak_degree_le (q : Direction k M) (hq : q.v ≠ 0) :
    2*q.m ≤ (k+1)*M := by
  let S := (Finset.univ : Finset (Fin (k+1)))
  let L := transport (lowerFlux (M:=M) S)
  obtain ⟨hR,hZ⟩ := (peak_mem S _ q.v).mp q.peak
  have he := (transport_lie _ _ _ (actual_flux_lie (M:=M) S)).RL q.v
  rw [hR,map_zero,sub_zero,hZ] at he
  have hi : @inner ℂ _ _ (L q.v) (L q.v) =
      weightAt M S q.m * @inner ℂ _ _ q.v q.v := by
    rw [← transport_raise_adjoint S q.v (L q.v),he,inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hi
  have hreal : ‖L q.v‖^2 = ((((k+1)*M : ℕ) : ℝ) - 2*q.m) * ‖q.v‖^2 := by
    apply Complex.ofReal_injective
    simpa [weightAt,S] using hi
  have hn : 0 ≤ ((((k+1)*M : ℕ) : ℝ) - 2*q.m) * ‖q.v‖^2 := by rw [← hreal]; exact sq_nonneg _
  have hw := nonneg_of_mul_nonneg_left hn (pow_pos (norm_pos_iff.mpr hq) 2)
  exact_mod_cast sub_nonneg.mp hw

theorem column_present_iff (hp : 1 ≤ p) (hl : 2 ≤ k) (hu : k ≤ 4) :
    (singleColumn M hp hl hu).v ≠ 0 ↔ bottomFlux p k ≤ M := by
  refine ⟨fun h => ?_,column_nonzero hp hl hu⟩
  have hd : 2*deficit p k ≤ (k+1)*M := peak_degree_le _ h
  interval_cases k <;> norm_num [bottomFlux,deficit] at hd ⊢ <;> omega

theorem six_present_iff (hp : 1 ≤ p) :
    (sixDirection p M).v ≠ 0 ↔ 5*p+1 ≤ M := by
  refine ⟨fun h => ?_,six_nonzero hp⟩
  have hd : 2*(15*p+3) ≤ 6*M := peak_degree_le _ h
  omega

theorem pair_present_iff (p : ℕ) (i : PairIndex p) :
    (pairDirection M p i).v ≠ 0 ↔ pairDeficit p i ≤ M := by
  constructor
  · intro h
    have hd : 2*pairDeficit p i ≤ 2*M := peak_degree_le _ h
    omega
  · intro h
    change realize M (Delta 1 ^ pairDeficit p i) ≠ 0
    rw [realize_eq (pair_flux h)]
    exact (map_ne_zero_iff _ (physicalEquiv 1 M).injective).mpr
      (fun he => pow_ne_zero _ (Delta_ne 1) (congrArg Subtype.val he))


end FQHEResearch.JainA06
