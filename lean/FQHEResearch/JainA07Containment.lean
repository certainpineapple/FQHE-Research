import FQHEResearch.JainA07Four

/-! The discarded low directions contribute a nonnegative form
on every subset. This comparison holds without prior exclusions. -/

namespace FQHEResearch.JainA07
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA06

variable {N k M c : ℕ} (q : Direction k M) (S : Finset (Fin (N+1)))

theorem selected_zero (h : S.card = k+1) (hm : q.m < c) (x : H N M)
    (hx : x ∈ (lowRelativeSpan S c)ᗮ) : onSubset q S x = 0 := by
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  rw [low_orthogonal_eq_relative S o ho,relative_equals_highest_sectors S o ho] at hx
  have hf : x ∈ highRelativeSpan (Finset.univ.map (inside (frame S h))) c := by
    rw [frame_set]
    exact hx
  rw [subset_zero_iff]
  intro h' v
  have hhigh := (slice_high_iff (frame S h) Finset.univ c x).mp hf v
  have hlow := high_le_low_orthogonal _ _ hhigh
  have he := excluded_le_low (fun _ : Unit => q) (fun _ => hm)
  exact (excluded_orthogonal (fun _ : Unit => q) _).mp
    (Submodule.orthogonal_le he hlow) ()

theorem selected_factor (h : S.card = k+1) (hm : q.m < c) (x : H N M) :
    onSubset q S (lowProjector S c x) = onSubset q S x := by
  have hz : onSubset q S (x - lowProjector S c x) = 0 :=
    selected_zero _ _ h hm _ ((lowRelativeSpan S c).sub_orthogonalProjection_mem_orthogonal x)
  rw [map_sub,sub_eq_zero] at hz
  exact hz.symm

theorem selected_square (h : S.card = k+1) (hm : q.m < c) (x : H N M) :
    ‖lowProjector S c x‖^2 =
      ‖lowProjector S c x - onSubset q S x‖^2 + ‖onSubset q S x‖^2 := by
  rw [← selected_factor q S h hm x,onSubset,dif_pos h]
  simp only [sq]
  exact (passSpace (frame S h) q)ᗮ.orthogonalProjectionFn_norm_sq _

theorem low_symmetric (x y : H N M) :
    @inner ℂ _ _ (lowProjector S c x) y = @inner ℂ _ _ x (lowProjector S c y) :=
  (lowRelativeSpan S c).inner_orthogonalProjection_left_eq_right x y

theorem subset_symmetric (x y : H N M) :
    @inner ℂ _ _ (onSubset q S x) y = @inner ℂ _ _ x (onSubset q S y) := by
  unfold onSubset
  split
  · rename_i h
    exact (passSpace (frame S h) q)ᗮ.inner_orthogonalProjection_left_eq_right x y
  · simp

end FQHEResearch.JainA07