import FQHEResearch.LaughlinE04Room
import FQHEResearch.LaughlinE04Target

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

variable {a b m r L M u d : ℕ}

def state (n m L : ℕ) (w : List ℕ) := readout n m L (ps n w)

/-- The specialized B-side tests reproduce the A-side tests, multiplying
each power sum by −(r−1). -/
theorem mirror_tests (h : Polar a b m r L M) (ha : 0 < a) (hL : L = u + r*(a-1))
    (F : Window a m L →ₗ[ℝ] ℝ) (d : ℕ) :
    ∃ G : Window b m M →ₗ[ℝ] ℝ, ∀ w, wt w = d →
      G (state b m M w) = (-((r-1 : ℕ) : ℝ)) ^ w.length * F (state a m L w) := by
  obtain ⟨hb,hab,v,hv,hh⟩ := h.room ha hL
  let x := coordinates a m L
  have hcap : Capped (complete x (r-1)) b := by
    rw [complete_pred _ (lt_of_lt_of_le (by decide : 0 < 2) h.denominator)]
    exact ((cap_elementary _).mul (cap_coordinates ha h.odd hL)).mono hab
  obtain ⟨T,hT,hp⟩ := substitute_powers x hcap
  have hg (j : ℕ) (hj : v < j) : T (g b r j) = 0 := by
    rw [substitute_g x T hp]
    exact cap_power ha h.odd hL hh _ hj
  obtain ⟨G,hG⟩ := descend hb h.odd hv hT hg F d
  refine ⟨G, fun w hw => ?_⟩
  rw [state, hG w hw, hp, map_smul, smul_eq_mul, state, read_ps]

/-- On all polar cuts the annihilator of the cross kernel on the left
vanishes on every truncated power sum of degree d. -/
theorem nondegenerate (h : Polar a b m r L M) (ha : 0 < a) (hL : L = u + r*(a-1))
    (F : Window a m L →ₗ[ℝ] ℝ)
    (hz : ∀ G : Window b m M →ₗ[ℝ] ℝ,
      moment (-(m:ℝ)) d (fun w => F (state a m L w) * G (state b m M w)) = 0) :
    ∀ w, wt w = d → F (state a m L w) = 0 := by
  obtain ⟨G,hG⟩ := mirror_tests h ha hL F d
  have hr := h.denominator
  have hm := h.odd
  have hc : 0 < (-(m:ℝ)) * (-((r-1 : ℕ) : ℝ)) := by
    rw [neg_mul_neg]
    have hm' : 0 < m := by omega
    have hr' : 0 < r-1 := by omega
    positivity
  apply moment_sq_zero hc d (fun w => F (state a m L w))
  rw [← moment_scale]
  refine Eq.trans ?_ (hz G)
  apply moment_congr
  intro w hw
  rw [hG w hw, smul_eq_mul]
  ring

end FQHEResearch.LaughlinE04
