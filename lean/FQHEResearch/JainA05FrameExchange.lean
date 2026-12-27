import FQHEResearch.JainA06TensorRange

/-! Paper I, §8. Two frames on the same group differ by permutations
of the internal and external labels. A six-body descendant still
transforms by exactly the exchange character of its highest vector. -/

open Equiv
namespace FQHEResearch.JainA05FrameExchange
open JainA02PhysicalHilbert JainA02FluxBasis JainA02PhysicalAdjoint JainA02FluxHilbert
open JainA01PhysicalPermutations JainA01LocalStatistics JainA01LocalRieszDirection
open JainA02LadderAlgebra JainA06

variable {n k M : ℕ} {I J : Type} [Fintype I] [Fintype J]
  (e : Fin (n+1) ≃ Fin (k+1) ⊕ I) (f : Fin (n+1) ≃ Fin (k+1) ⊕ J)

omit [Fintype I] [Fintype J] in
theorem change_labels (he : Finset.univ.map (inside e) = Finset.univ.map (inside f)) :
    ∃ σ : Perm (Fin (k+1)), ∀ i, inside e (σ i) = inside f i := by
  have h (i : Fin (k+1)) : ∃ j, inside e j = inside f i := by
    have hm : inside f i ∈ Finset.univ.map (inside e) := by
      rw [he]
      exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
    obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hm
    exact ⟨j,hj⟩
  choose a ha using h
  have hi : Function.Injective a := by
    intro i j hij
    apply (inside f).injective
    rw [← ha,← ha,hij]
  exact ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.mp hi),ha⟩

theorem change_config (σ : Perm (Fin (k+1))) (hs : ∀ i, inside e (σ i) = inside f i)
    (v : I → Fin (M+1)) (a : Config k M) :
    mergeCfg e a v = mergeCfg f (cfgPull σ a) (outerCfg f (mergeCfg e 0 v)) := by
  have hi : innerCfg f (mergeCfg e a v) = cfgPull σ a := by
    funext i
    change mergeCfg e a v (inside f i) = a (σ i)
    rw [← hs]
    exact congrFun (inner_merge e a v) (σ i)
  have ho : outerCfg f (mergeCfg e a v) = outerCfg f (mergeCfg e 0 v) := by
    funext j
    unfold outerCfg mergeCfg
    cases h : e (f.symm (Sum.inr j)) with
    | inr l => rfl
    | inl i =>
      obtain ⟨l,rfl⟩ := σ.surjective i
      have hh : f.symm (.inr j) = inside e (σ l) := e.apply_eq_iff_eq_symm_apply.mp h
      rw [hs] at hh
      exact False.elim (Sum.inr_ne_inl (f.symm.injective hh))
  rw [← hi,← ho,merge_split]

theorem change_slice (he : Finset.univ.map (inside e) = Finset.univ.map (inside f))
    (v : I → Fin (M+1)) : ∃ σ : Perm (Fin (k+1)), ∃ w : J → Fin (M+1),
      ∀ x : H n M, sliceH e v x = permH σ (sliceH f w x) := by
  obtain ⟨σ,hs⟩ := change_labels e f he
  refine ⟨σ,outerCfg f (mergeCfg e 0 v),?_⟩
  intro x
  obtain ⟨g,rfl⟩ := (physicalEquiv n M).surjective x
  rw [sliceH_apply,sliceH_apply,permH,transport_apply]
  apply congrArg (physicalEquiv k M)
  apply coeffVector_injective
  funext a
  rw [slice_coeff,permFlux_coeff,slice_coeff,change_config e f σ hs v a]

end FQHEResearch.JainA05FrameExchange
