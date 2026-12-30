import FQHEResearch.JainA09Residual
import FQHEResearch.JainA09Rank
import FQHEResearch.ChargedB07FourSix

/-! Paper I, §28. The three sectors strictly above the threshold
use only the verified translation equations of B.29. -/

namespace FQHEResearch.JainA09HigherCounts
open FQHEResearch Module
open JainA02RelativeIdeal JainA02FluxBasis
open JainA09Profile JainA09Peaks JainA09Threshold JainA09Residual JainA09Rank
open JainA09Kernels JainA09Descendants JainA09Internal JainA09Exchange

variable {d : ℕ}

noncomputable def chartMap : (ℕ → ℂ) →ₗ[ℂ] P 5 :=
  (ChargedB06.dress 5 2).comp (ChargedB06.chart 5 7)

theorem chart_eq (hd : 18 ≤ d) :
    (ChargedB06.highest 6 7 d).map chartMap = profile 5 2 (15+d) ⊓ FluxSpace 5 12 := by
  ext f
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨restore_delta (ChargedB06.to_chart (n:=5) (by decide) hc),
      ChargedB06.dress_flux (ChargedB06.chart_flux c) 2⟩
  · intro hf
    by_cases hn : f = 0
    · rw [hn]
      exact Submodule.zero_mem _
    obtain ⟨v,hv,rfl⟩ := remove_delta hd hf.1 hf.2 hn
    obtain ⟨c,hc,rfl⟩ := ChargedB06.from_chart (by decide) hv
    exact ⟨c,hc,rfl⟩

theorem chart_rank (hd : 18 ≤ d) :
    finrank ℂ (profile 5 2 (15+d) ⊓ FluxSpace 5 12 : Submodule ℂ (P 5)) =
      finrank ℂ (ChargedB06.highest 6 7 d) := by
  let T := (ChargedB06.highest 6 7 d).subtype
  have hi : Function.Injective (chartMap.comp T) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro c hc
    apply Subtype.ext
    apply ChargedB06.chart_injective (n:=5) c.prop.1 (by decide)
    apply ChargedB06.dress_injective 5 2
    rw [map_zero]
    exact hc
  have h := LinearMap.finrank_range_of_inj hi
  unfold T at h
  rw [LinearMap.range_comp,Submodule.range_subtype,chart_eq hd] at h
  exact h

variable (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hg hg6

theorem above_count (hd : 18 < d) :
    finrank ℂ (highest Finset.univ (fullKernel 2 12 g g6) (15+d)) =
      finrank ℂ (ChargedB06.highest 6 7 d) := by
  rw [full_above g g6 hg hg6 (by unfold JainA01LocalRieszDirection.sixCut; omega)]
  exact (rank_transfer _ _ (profile_peak (p:=2) (m:=15+d))).trans (chart_rank hd.le)

theorem above_counts :
    finrank ℂ (highest Finset.univ (fullKernel 2 12 g g6) 34) = 1 ∧
    finrank ℂ (highest Finset.univ (fullKernel 2 12 g g6) 35) = 3 ∧
    finrank ℂ (highest Finset.univ (fullKernel 2 12 g g6) 36) = 0 := by
  obtain ⟨_,a,b,c⟩ := TwoHoles.six_before
  exact ⟨(above_count (d:=19) g g6 hg hg6 (by decide)).trans a,
    (above_count (d:=20) g g6 hg hg6 (by decide)).trans b,
    (above_count (d:=21) g g6 hg hg6 (by decide)).trans c⟩

end FQHEResearch.JainA09HigherCounts
