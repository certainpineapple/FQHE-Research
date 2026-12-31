import FQHEResearch.StaticD06Physical
import FQHEResearch.StaticD06Cancellation

/-! Transfer to the original connected Rayleigh values, using the
sum of excess energies on all seven cuts. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four Filter Topology
noncomputable section

variable {p M : ℕ}

def spectrum (p M : ℕ) := physicalValues p M (connectedFour p M)

theorem physical_approx (hm : 2 * cutoff p < M) {δ : ℝ}
    (h : ∀ f, Relative 4 M f → Physical p f → 0 < fockMass M f →
      |connectedFour p M f - separated p M f| ≤ δ * fockMass M f) :
    Approx p M (spectrum p M) δ := by
  have he (f : P 4) (hr : Relative 4 M f) (hs : Physical p f) (hn : 0 < fockMass M f) :
      |connectedFour p M f / fockMass M f - separated p M f / fockMass M f| ≤ δ := by
    rw [← sub_div, abs_div,abs_of_pos hn,div_le_iff₀ hn]
    exact h f hr hs hn
  constructor
  · rintro _ ⟨f,hr,hs,hn,rfl⟩
    exact ⟨_,separated_mem hm hs hn,he f hr hs hn⟩
  · intro a b hab
    obtain ⟨f,hr,hs,hn,hv,hw⟩ := realize hm hab
    refine ⟨_,⟨f,hr,hs,hn,rfl⟩,?_⟩
    rw [← hv,← hw]
    exact he f hr hs hn

theorem separated_width (hp : 3 ≤ p) (hm : 2 * cutoff p < M) :
    width (physicalValues p M (separated p M)) = prediction p (M%2) := by
  have h : |width (physicalValues p M (separated p M)) - prediction p (M%2)| ≤ 2*0 := by
    apply width_estimate hp
    · rintro _ ⟨f,_,hs,hn,rfl⟩
      exact ⟨_,separated_mem hm hs hn,by simp⟩
    · intro a b hab
      obtain ⟨f,hr,hs,hn,hv,hw⟩ := realize hm hab
      exact ⟨_,⟨f,hr,hs,hn,rfl⟩,by rw [← hv,← hw]; simp⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using h))

theorem reduce_limits (hp : 3 ≤ p) (L : ℝ) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (hn : ∀ M, 0 ≤ η M)
    (h : ∀ᶠ M in atTop, ∀ f, Relative 4 M f → Physical p f →
      (∑ e, pair p e (lowest f)) ≤ L * fockMass M f ∧
      (1-η M) * fullExtra p M f ≤ ∑ t, extra p M f t ∧
      (∑ t, extra p M f t) ≤ (1+η M) * fullExtra p M f ∧
      matchesEnergy p M f = separated p M f) :
    Tendsto (subsequence (spectrum p) 0) atTop (𝓝 (prediction p 0)) ∧
    Tendsto (subsequence (spectrum p) 1) atTop (𝓝 (prediction p 1)) := by
  apply both_limits (δ := fun M => η M * L) hp (by simpa using hη.mul_const L)
  filter_upwards [h,eventually_gt_atTop (2 * cutoff p)] with M hM hm
  apply physical_approx hm
  intro f hr hs _
  obtain ⟨hb,hl,hu,he⟩ := hM f hr hs
  rw [← he,mul_assoc]
  exact comparison_uniform hr (hn M) hb hl hu

end
end FQHEResearch.StaticD06
