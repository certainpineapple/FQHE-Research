import FQHEResearch.ChargedF03Branches
import FQHEResearch.JainA05RankStabilityLocalDet
import FQHEResearch.JainA02FluxBasis

/-! The two-level image lies in the capped polynomial-row space.
The degree bound is read from the actual LLL expansion. The row-space
membership uses the full Plücker expansion before the integral. -/

namespace FQHEResearch.ManyHoles
open JainA02RelativeIdeal JainA02FluxBasis JainA05LocalRows
open JainA05RankStability.Exterior

noncomputable def W (s h p : ℕ) : Submodule ℂ (P (q s h)) :=
  U (q s h) p ⊓ FluxSpace (q s h) (flux s h p)

variable {m k : ℕ}

theorem actual_bounded (p : ℕ) (v : chargedLiteralExterior m (k+1)) :
    chargedPowerActualLinear p m k v ∈ FluxSpace k (p*k+m) := by
  rw [chargedPowerActualLinear_eq,chargedPowerActualProjection]
  apply Submodule.sum_mem
  intro j _
  intro i
  by_cases h : chargedB01PowerIntegralCoeff p m (chargedPowerPhysicalBasisF p m k)
      (chargedPowerPhysicalBasisG p m k) (chargedLiteralExteriorTensorEquiv m (k+1) v).val j = 0
  · rw [h,map_zero,MvPolynomial.degreeOf_zero]
    exact Nat.zero_le _
  · rw [MvPolynomial.degreeOf_monomial_eq _ _ h]
    exact Nat.le_of_lt_succ (j i).isLt

theorem actual_wedge (p : ℕ) (A : Matrix (Fin (k+1)) (Fin 2 × Fin (m+2)) ℂ) :
    chargedPowerActualLinear p m k (chargedB02Wedge A) ∈ U k p := by
  let z := (((p*k+m:ℕ):ℂ)+2)^(k+1)
  change z⁻¹ • chargedPowerLiteralProjection p m k (chargedB02Wedge A) ∈ _
  apply Submodule.smul_mem
  rw [← chargedPowerActualProjection_scaled,chargedB02Wedge_scaled,← localDet_power]
  exact Submodule.subset_span ⟨_,rfl⟩

theorem actual_U (p : ℕ) (v : chargedLiteralExterior m (k+1)) :
    chargedPowerActualLinear p m k v ∈ U k p := by
  let A := fun S : chargedWedgeIndex (m+2) (k+1) =>
    Matrix.of (fun i r => if chargedWedgeTuple S i = r then (1:ℂ) else 0)
  have hv : v = ∑ S, v S • chargedB02Wedge (A S) := by
    funext T
    simp only [Finset.sum_apply,Pi.smul_apply]
    change v T = ∑ S, v S • (chargedWedgeBasisTensor S).val (chargedWedgeTuple T)
    simp [chargedWedgeBasisTensor_eval]
  rw [hv,map_sum]
  exact Submodule.sum_mem _ fun S _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (actual_wedge p (A S))

theorem CF_le_W (s h p : ℕ) : CF s h p ≤ W s h p := by
  rintro _ ⟨v,rfl⟩
  exact ⟨actual_U p v,actual_bounded p v⟩

end FQHEResearch.ManyHoles
