import FQHEResearch.ChargedB05Parent

/-! At exactly six particles the spectator set is empty. Its extraction
reduces to a permutation of the spherical flux coefficients. This also
covers the four- and five-particle cases, where QAt is identically zero. -/

namespace FQHEResearch.ManyHoles
open JainA01SpectatorTensor JainA01SpectatorLadders JainA01PhysicalPermutations
open JainA02FluxBasis JainA02PhysicalHilbert JainA01DirectionalQ
open JainA01OriginalHamiltonian JainA05LocalRows JainA05LocalOrders

variable {k M p : ℕ}

theorem empty_extract {J : Type*} [Fintype J] [IsEmpty J] (e : Fin 6 ≃ Fin 6 ⊕ J)
    (v : J → Fin (M+1)) (f : FluxSpace 5 M) :
    spectatorExtract e v f = permFlux (e.trans (Equiv.sumEmpty _ _)) f := by
  apply coeffVector_injective
  funext a
  rw [spectatorExtract_coeff,permFlux_coeff]
  apply congrArg (coeffVector f)
  funext i
  unfold mergeCfg cfgPull
  rw [Equiv.trans_apply]
  cases e i with
  | inl j => rfl
  | inr j => exact isEmptyElim j

theorem six_zero (hp : 1 ≤ p) (f : FluxSpace k M) (hf : f.val ∈ U k p)
    (S : Finset (Fin (k+1))) : QAt p S (physicalEquiv k M f) = 0 := by
  classical
  by_cases hn : 6 < k+1
  · exact Exciton.six_zero hp hn f hf S
  by_cases hs : S.card = 6
  · have hk : k = 5 := by
      have hu := Finset.card_le_univ S
      rw [Fintype.card_fin] at hu
      omega
    subst k
    let J := {i // i ∉ S}
    let e := frameFor S hs
    have hc := Fintype.card_congr e
    simp only [Fintype.card_sum,Fintype.card_fin] at hc
    letI : IsEmpty J := Fintype.card_eq_zero_iff.mp (by
      change 5+1 = 6 + Fintype.card J at hc
      omega)
    rw [QAt,dif_pos hs,directionalQ_zero_iff]
    intro v r
    rw [spectatorExtractH_apply,empty_extract,permFlux_of_parity f (U_le_K _ _ hp hf).1]
    exact Exciton.six_orthogonal hp _ (Submodule.smul_mem _ _ hf) r
  · simp [QAt,hs]

end FQHEResearch.ManyHoles
