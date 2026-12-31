import FQHEResearch.StaticD06Estimate
import FQHEResearch.StaticD06JetChannels
import FQHEResearch.StaticD06Table

/-! D06. Four-body spectral widths of the planar two-level contact.
All seven labelled subcluster forms are eliminated before restriction
to the statistics character. Widths use Rayleigh values on the full
zero-center relative block at the actual degree M. -/

namespace FQHEResearch.StaticD06
open StaticD03 StaticD03.Plane StaticD05 StaticD05.Four Filter Topology
noncomputable section

/-- Inclusion-exclusion (D.14) applied to the coefficient sum (D.2). -/
def planarFour (p M : ℕ) (f : P 4) :=
  minimum (fun F => ∑ e, planarContact p M e F) (Lifts M f) -
    (∑ t : Fin 7, if t.val < 4 then
      minimum (fun F => ∑ e, if Inside t e then planarContact p M e F else 0) (Lifts M f)
      else 0) + ∑ e, minimum (planarContact p M e) (Lifts M f)

def planarValues (p M : ℕ) := physicalValues p M (planarFour p M)

variable {p M : ℕ}

theorem planar_four_eq (hp : 3 ≤ p) (M : ℕ) : planarFour p M = oscConnected p M := by
  have he (e : Edge) : planarContact p M e = oscillatorContact p M e :=
    funext fun F => planar_eq p M e F hp
  funext f
  simp only [planarFour,he]
  rfl

theorem planar_approx (hp : 3 ≤ p) :
    ∀ᶠ M in atTop, Approx p M (planarValues p M) (tolerance p M) := by
  filter_upwards [eventual_comparison hp,eventually_gt_atTop (2*cutoff p)] with M h hm
  rw [planarValues,planar_four_eq hp]
  have he (f : P 4) (hr : Relative 4 M f) (hs : Physical p f) (hn : 0 < fockMass M f) :
      |oscConnected p M f / fockMass M f - separated p M f / fockMass M f| ≤
        tolerance p M := by
    rw [← sub_div,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    exact h f hr hs
  constructor
  · rintro _ ⟨f,hr,hs,hn,rfl⟩
    exact ⟨_,separated_mem hm hs hn,he f hr hs hn⟩
  · intro a b hab
    obtain ⟨f,hr,hs,hn,hv,hw⟩ := realize hm hab
    refine ⟨_,⟨f,hr,hs,hn,rfl⟩,?_⟩
    rw [← hv,← hw]
    exact he f hr hs hn

theorem planar_limits (hp : 3 ≤ p) :
    Tendsto (subsequence (planarValues p) 0) atTop (𝓝 (prediction p 0)) ∧
    Tendsto (subsequence (planarValues p) 1) atTop (𝓝 (prediction p 1)) :=
  both_limits hp (tolerance_zero p) (planar_approx hp)

/-- Both parity limits and the finite pair-matrix rule (D.44). -/
theorem finite_pair_limits (hp : 3 ≤ p) (ε : ℕ) (hε : ε < 2) :
    Tendsto (fun n => width (planarValues p (2*n+ε))) atTop (𝓝 (prediction p ε)) ∧
    IsGreatest ((fun t : ℕ × ℕ => scale p * excess p t.1 t.2) ''
      (↑(candidates p ε) : Set (ℕ × ℕ))) (prediction p ε) :=
  ⟨parity_limit hp hε (tolerance_zero p) (planar_approx hp),prediction_finite hp ε⟩

/-- Fermionic filling 2/9, in the normalization of (D.2). -/
theorem planar_two_ninths :
    Tendsto (fun n => width (planarValues 4 (2*n))) atTop (𝓝 (19684/39429)) ∧
    Tendsto (fun n => width (planarValues 4 (2*n+1))) atTop (𝓝 (5453/217646)) :=
  two_ninths_limits (tolerance_zero 4) (planar_approx (by decide : 3 ≤ 4))

end
end FQHEResearch.StaticD06
