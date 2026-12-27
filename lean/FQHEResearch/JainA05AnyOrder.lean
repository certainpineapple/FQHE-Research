import FQHEResearch.JainA05Inclusion

/-! Paper I, §8. Below m = 15p+3, every higher-body summand is
already zero on the A02 space. Its matrix may vary by subset. -/

namespace FQHEResearch.JainA05AnyOrder
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA05Eigenspace
open JainA05BodySum JainA05Uniform JainA05Descent JainA05Inclusion
open JainA05HighBody JainA05Cutoff

variable {k p r T : ℕ} {b E : ℂ} {B : Terms (N k) (flux k p)} {A : Blocks (flux k p)}

def HighCutoff {n M : ℕ} (r T : ℕ) (B : Terms n M) : Prop :=
  ∀ S ∈ bodySets n r, 6 ≤ S.card → Truncated S T (B S)

theorem higher_vanish (hp : 1 ≤ p) (ht : T < 15*p+3)
    (hc : HighCutoff r T B) (f : Z k p) :
    ∀ S ∈ bodySets (N k) r, min r 5 < S.card → B S (toSphere k p f) = 0 := by
  let g : ℕ → ℝ := fun _ => 1
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  obtain ⟨hs,hz⟩ := (physical_kernel_iff_Z k p g hg (ZtoFlux k p f)).mp f.prop
  intro S hS h
  have h6 : 6 ≤ S.card := by have := body_mem.mp hS; omega
  exact high_body_zero (count_eq k) hp ht g hg (ZtoFlux k p f) hs hz S h6 _ (hc S hS h6)

theorem all_orders (hp : 1 ≤ p) (ht : T < 15*p+3) (ho : Obstruction k p T hp)
    (ha : Uniform p (min r 5) T B A) (hc : HighCutoff r T B)
    (he : interaction r b B (target k p hp) = E • target k p hp) :
    Degeneracy k p r b E B := by
  have hz := higher_vanish hp ht hc
  have hl : interaction (min r 5) b B (target k p hp) = E • target k p hp :=
    (interaction_eq_of_zero (min_le_left r 5) b B (target k p hp)
      (hz ⟨physicalNative k p,native_mem k p hp⟩)).symm.trans he
  have hs := ho _ (min_le_right r 5) B A ha b E hl
  refine degeneracy_of_kills hp ?_ he
  intro f S hS
  by_cases hh : min r 5 < S.card
  · exact hz f S hS hh
  · exact hs.termwise f S (body_mem.mpr ⟨(body_mem.mp hS).1,le_of_not_gt hh⟩)

/-- The common cutoff in the paper implies the weaker hypothesis above. -/
theorem high_of_common (hc : CommonCutoff r T B) : HighCutoff r T B :=
  fun S hS _ => hc S hS

end FQHEResearch.JainA05AnyOrder
