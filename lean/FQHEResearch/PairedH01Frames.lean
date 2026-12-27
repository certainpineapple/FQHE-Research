import FQHEResearch.PairedH01Hamiltonian

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01PhysicalRiesz
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA01SpectatorAdjoint
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA01SpectatorRaising
open FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainA01EllBinding
open FQHEResearch.JainA02OriginalSinglet
open FQHEResearch.JainA02OriginalSixEmpty
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainActualPartial

/-- Exchange statistics transport all tests between arbitrary
labellings, including permutations that move the cluster. -/
theorem compare_rows {n M p : ℕ} {J J' : Type*} [Fintype J] [Fintype J']
    (e : Fin (n+1) ≃ Fin 6 ⊕ J) (e' : Fin (n+1) ≃ Fin 6 ⊕ J')
    (t : Parameter) (f : FluxSpace n M)
    (hpar : ∀ σ : Equiv.Perm (Fin (n+1)), rename σ f.val =
      (((Equiv.Perm.sign σ : ℤ) : P n)^(p-1))*f.val)
    (h : ∀ v : J → Fin (M+1), localRow p M t (spectatorExtractH e v (physicalEquiv n M f)) = 0)
    (v : J' → Fin (M+1)) :
    localRow p M t (spectatorExtractH e' v (physicalEquiv n M f)) = 0 := by
  have hc : Fintype.card J = Fintype.card J' := by
    have h₁ := Fintype.card_congr e
    have h₂ := Fintype.card_congr e'
    simp only [Fintype.card_fin, Fintype.card_sum] at h₁ h₂
    omega
  let τ := Fintype.equivOfCardEq hc
  let σ := compareFrame e e' τ
  let a : ℂ := (((Equiv.Perm.sign σ:ℤ):ℂ)^(p-1))
  have ha : a ≠ 0 := by
    apply pow_ne_zero
    exact_mod_cast (Units.ne_zero (Equiv.Perm.sign σ))
  have he := spectatorExtract_compare e e' τ v f
  change spectatorExtract e' v (permFlux σ f) = _ at he
  rw [permFlux_of_parity f hpar σ, map_smul] at he
  have hx : a • spectatorExtractH e' v (physicalEquiv n M f) =
      spectatorExtractH e (v ∘ τ) (physicalEquiv n M f) := by
    simpa only [spectatorExtractH_apply, map_smul] using congrArg (physicalEquiv 5 M) he
  have hz := h (v ∘ τ)
  rw [← hx, ← raw_inner, inner_smul_right, raw_inner] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

theorem contacts_iff_initial (k p : ℕ) (hp : 0 < p) (t : Parameter) (g : ℕ → ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (f : FluxSpace (N k) (flux k p))
    (hpar : ∀ σ : Equiv.Perm (Fin (N k+1)), rename σ f.val =
      (((Equiv.Perm.sign σ : ℤ) : P (N k))^(p-1))*f.val)
    (h0 : H0 p g (physicalEquiv _ _ f) = 0) :
    (∀ S : Finset (Fin (N k+1)), contactAt p t S (physicalEquiv _ _ f) = 0) ↔
    ∀ v : Block (k+3) false → Fin (flux k p+1),
      localRow p (flux k p) t (spectatorExtractH (initialSplit k) v (physicalEquiv _ _ f)) = 0 := by
  have hR := (original_zero_modes_singlet k p hp g hg f hpar h0).1
  have bind (S : Finset (Fin (N k+1))) (hS : S.card = 6) :
      contactAt p t S (physicalEquiv _ _ f) = 0 ↔
      ∀ v : {i // i ∉ S} → Fin (flux k p+1),
        localRow p (flux k p) t (spectatorExtractH (frameFor S hS) v (physicalEquiv _ _ f)) = 0 := by
    have hz := original_six_channels_empty k p hp g hg f hpar h0 S hS
    obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hrel := (lowProjector_zero_iff S o ho (sixCut p) f).mp hz
    rw [contactAt, dif_pos hS]
    apply penalty_iff _ p hp t f hR hpar
    rw [frame_clusterSet, ← relative_equals_highest_sectors S o ho]
    exact (relativeH_mem S o (sixCut p) f).mpr hrel
  constructor
  · intro h
    let S := clusterSet (initialSplit k)
    have hs : S.card = 6 := clusterSet_card _
    exact compare_rows (frameFor S hs) (initialSplit k) t f hpar ((bind S hs).mp (h S))
  · intro h S
    by_cases hS : S.card = 6
    · exact (bind S hS).mpr (compare_rows (initialSplit k) (frameFor S hS) t f hpar h)
    · simp [contactAt,hS]

end FQHEResearch.PairedH01
