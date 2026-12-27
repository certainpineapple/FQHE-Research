import FQHEResearch.JainA06Exchange

/-! §13. Slicing detects the full angular filtration in both directions. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation

variable {N M k : ℕ} {J : Type*} [Fintype J]
  (e : Fin (N+1) ≃ Fin (k+1) ⊕ J) (S : Finset (Fin (k+1)))

theorem slice_high (v : J → Fin (M+1)) (c : ℕ) (x : H N M)
    (hx : x ∈ highRelativeSpan (S.map (inside e)) c) :
    sliceH e v x ∈ highRelativeSpan S c := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨f,m,r,hm,hR,hZ,rfl⟩ := hw
    rw [sliceH_apply,slice_descend]
    apply Submodule.subset_span
    refine ⟨slice e v f,m,r,hm,?_,?_,rfl⟩
    · rw [← slice_raise,hR,map_zero]
    · rw [← slice_z,hZ,map_smul]
      simp only [weightAt,Finset.card_map]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem slice_low (v : J → Fin (M+1)) (c : ℕ) (x : H N M)
    (hx : x ∈ lowRelativeSpan (S.map (inside e)) c) :
    sliceH e v x ∈ lowRelativeSpan S c := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨f,m,r,hm,hR,hZ,rfl⟩ := hw
    rw [sliceH_apply,slice_descend]
    apply Submodule.subset_span
    refine ⟨slice e v f,m,r,hm,?_,?_,rfl⟩
    · rw [← slice_raise,hR,map_zero]
    · rw [← slice_z,hZ,map_smul]
      simp only [weightAt,Finset.card_map]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem slice_separates (x : H N M) (hx : ∀ v, sliceH e v x = 0) : x = 0 := by
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  suffices f = 0 by rw [this,map_zero]
  apply coeffVector_injective
  funext a
  have ht := hx (outerCfg e a)
  rw [sliceH_apply,map_eq_zero_iff _ (physicalEquiv k M).injective] at ht
  rw [← merge_split e a,← slice_coeff,ht,map_zero,map_zero]
  rfl

theorem slice_high_iff (c : ℕ) (x : H N M) :
    x ∈ highRelativeSpan (S.map (inside e)) c ↔
    ∀ v, sliceH e v x ∈ highRelativeSpan S c := by
  refine ⟨fun hx v => slice_high e S v c x hx,fun hx => ?_⟩
  have ht : x ∈ lowRelativeSpan (S.map (inside e)) c ⊔
      highRelativeSpan (S.map (inside e)) c := by
    rw [low_high_sup]; exact Submodule.mem_top
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp ht
  have hz : a = 0 := by
    apply slice_separates e
    intro v
    have hm := hx v
    rw [← he,map_add] at hm
    have hn := (highRelativeSpan S c).sub_mem hm (slice_high e S v c b hb)
    rw [add_sub_cancel_right] at hn
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
      (high_le_low_orthogonal S c hn) _ (slice_low e S v c a ha))
  rwa [← he,hz,zero_add]

theorem slice_relative_iff (o : Fin (k+1)) (ho : o ∈ S) (c : ℕ) (f : FluxSpace N M) :
    f.val ∈ relativeIdeal (inside e o) (S.map (inside e)) c ↔
    ∀ v, (slice e v f).val ∈ relativeIdeal o S c := by
  rw [← relativeH_mem,relative_equals_highest_sectors _ _ (Finset.mem_map_of_mem (inside e) ho),
    slice_high_iff]
  simp_rw [sliceH_apply,← relative_equals_highest_sectors S o ho,relativeH_mem]

end FQHEResearch.JainA06
