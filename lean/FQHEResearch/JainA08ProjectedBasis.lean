import FQHEResearch.JainA08PhysicalSampling
import FQHEResearch.JainA08Normalization

/-! Paper I, §24. Any d distinct choices of positive native flux
give a basis after restoring common flux and fixing the root coefficient. -/

namespace FQHEResearch.JainA08ProjectedBasis
open FQHEResearch.JainA08PhysicalSampling
open FQHEResearch.JainA08Normalization
open FQHEResearch.JainA08RootValue
open FQHEResearch.JainA08Singlets
open FQHEResearch.JainA08Original
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainActualPartial
open FQHEResearch.JainCuspNormal

noncomputable def toSqueezed (k p : ℕ) (hp : 1 ≤ p) :
    W k p →ₗ[ℂ] squeezedSinglets (count_eq k) p :=
  ((particleComplexEquiv (k+2)).toLinearMap.comp (W k p).subtype).codRestrict _ (by
    intro f
    rw [(original_squeezing p (count_eq k) (by omega) hp).1]
    change f.val ∈ Zpair k p
    rw [← (original_W_eq_Z k p hp).1]
    exact f.prop)

theorem toSqueezed_surjective (k p : ℕ) (hp : 1 ≤ p) :
    Function.Surjective (toSqueezed k p hp) := by
  intro f
  have hw : (particleComplexEquiv (k+2)).symm f.val ∈ W k p := by
    rw [(original_W_eq_Z k p hp).1]
    change particleComplexEquiv (k+2) ((particleComplexEquiv (k+2)).symm f.val) ∈ Z k p
    rw [AlgEquiv.apply_symm_apply]
    exact (original_squeezing p (count_eq k) (by omega) hp).1.le f.prop
  exact ⟨⟨_,hw⟩,Subtype.ext ((particleComplexEquiv (k+2)).apply_symm_apply f.val)⟩

theorem projected_span (k p : ℕ) (hp : 1 ≤ p)
    (q : Fin ((k+4)/2) → ℕ) (hq : Function.Injective q) :
    Submodule.span ℂ (Set.range (fun i => projected k p (q i) hp)) = ⊤ := by
  by_contra h
  obtain ⟨L,hne,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have hL : L.comp (toSqueezed k p hp) = 0 := by
    apply sample_dual k p hp q hq
    intro i
    have hz : L (projected k p (q i) hp) = 0 :=
      hker (Submodule.subset_span (Set.mem_range_self i))
    change L (((physicalParameter (q i))^2)⁻¹ •
      toSqueezed k p hp (stateVec k p (q i))) = 0 at hz
    rw [map_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (pow_ne_zero _ (parameter_ne _)))
  apply hne
  ext f
  obtain ⟨x,rfl⟩ := toSqueezed_surjective k p hp f
  exact LinearMap.congr_fun hL x

/-- The index q denotes the physical parameter q+1, as in A02. -/
theorem original_projected_basis (k p : ℕ) (hp : 1 ≤ p)
    (q : Fin ((k+4)/2) → ℕ) (hq : Function.Injective q) :
    LinearIndependent ℂ (fun i => projected k p (q i) hp) ∧
    Submodule.span ℂ (Set.range (fun i => projected k p (q i) hp)) = ⊤ ∧
    ∀ i, rootFunctional (count_eq k) p (projected k p (q i) hp) = 1 := by
  have hs := projected_span k p hp q hq
  refine ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hs.ge ?_,hs,
    fun i => projected_root k p (q i) hp⟩
  rw [Fintype.card_fin,(original_squeezing p (count_eq k) (by omega) hp).2]
  unfold N
  omega

end FQHEResearch.JainA08ProjectedBasis
