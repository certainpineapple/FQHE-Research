import FQHEResearch.ChargedB05Functional
import FQHEResearch.JainA09SixLocal
import FQHEResearch.JainA05LocalOrders

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows MvPolynomial JainA05RankStability.Exterior JainA05Detector
open JainA02FluxBasis JainA02PhysicalAdjoint JainA01SpectatorLadders JainA01SpectatorTensor
open JainA01LocalRieszDirection JainA02PhysicalHilbert JainA01OriginalHamiltonian
open JainA02FluxOperators JainA05Alternant JainA05Eigenspace
open JainA02LadderAlgebra JainA02PhysicalRelative JainA05LocalKernel JainA05LocalOrders
open JainA09SixLocal JainA09Internal JainA01DirectionalQ

variable {N p M : ℕ}

/-- The Eq. (22) orthogonality extends to every physical descendant,
since the six-particle differential row space is closed under raising. -/
theorem six_orthogonal (hp : 1 ≤ p) (f : FluxSpace 5 M) (hf : f.val ∈ U 5 p)
    (r : ℕ) : @inner ℂ _ _
      (descent (transport (lowerFlux Finset.univ)) r (localDirection p M))
      (physicalEquiv 5 M f) = 0 := by
  induction r generalizing f with
  | zero =>
    have hk := U_le_K _ _ hp hf
    have hex := (exchange_iff p f).mpr hk.1
    have hi : physicalEquiv _ _ f ∈ internal Finset.univ p := by
      rw [JainA09Internal.internal_mem]
      intro T hT _ o ho
      exact (relativeH_mem _ _ _ _).mpr (hk.2 T hT o ho)
    have hh := internal_high hp (show physicalEquiv _ _ f ∈
        exchangeSpace p M ⊓ internal Finset.univ p from ⟨hex,hi⟩)
    rw [descent,localDirection_inner p M hp _ hex hh,ell_physical]
    exact U_ell hp hf
  | succ r ih =>
    rw [descent,← transport_raise_adjoint,transport_apply]
    exact ih _ (U_raise hf)

theorem six_zero (hp : 1 ≤ p) (hn : 6 < N+1) (f : FluxSpace N M)
    (hf : f.val ∈ U N p) (S : Finset (Fin (N+1))) :
    QAt p S (physicalEquiv N M f) = 0 := by
  classical
  by_cases hs : S.card = 6
  · let J := {i // i ∉ S}
    let e := frameFor S hs
    have hc := Fintype.card_congr e
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hc
    let q := Fintype.card J - 1
    let a : J ≃ Fin (q+1) := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      change Fintype.card J = Fintype.card J - 1 + 1
      change N+1 = 6 + Fintype.card J at hc
      omega)
    rw [QAt,dif_pos hs,directionalQ_zero_iff]
    intro v r
    rw [spectatorExtractH_apply]
    apply six_orthogonal hp
    rw [extracted e a]
    exact coefficient_U _ _ hp hf
  · simp [QAt,hs]

/-- Equation (C.1) specialized to the original sphere parent, all
fluxes and at least seven particles. No singlet hypothesis is used. -/
theorem U_original (hp : 1 ≤ p) (hn : 6 < N+1) (f : FluxSpace N M)
    (hf : f.val ∈ U N p) (g : ℕ → ℝ) (g₆ : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg₆ : 0 < g₆) :
    JainA08Occupation.Statistics p f.val ∧
      originalH p g g₆ (physicalEquiv N M f) = 0 := by
  have h := (K_physical p g hg f).mp (U_le_K _ _ hp hf)
  exact ⟨h.1,(originalH_zero_iff p g g₆ hg hg₆ _).mpr ⟨h.2,six_zero hp hn f hf⟩⟩

end FQHEResearch.Exciton
