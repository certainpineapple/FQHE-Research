import FQHEResearch.StaticD05FiveWidthBounded
import FQHEResearch.StaticD05FiveFourActualUpper
import FQHEResearch.StaticD05DeltaNull
import FQHEResearch.StaticD05FirstFour

/-! Literal final D05 closure for p=1,2. The positive signed
five-particle trial and the exact null competitor use the SAME
physical degree, giving persistent Rayleigh width along a cofinal
subsequence. The existing lower orders and p>=3 branch are reused. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD04 Filter
open scoped StaticD04 Topology
noncomputable section

theorem five_connected_positive_eventually {p : ℕ} (hp : p=1 ∨ p=2) :
    ∃ γ : ℝ,0<γ ∧ ∀ᶠ n : ℕ in atTop,
      fivePhysicalTrial p n∈units 5 p (n+4*(p-1)) ∧
      γ/2≤connected p (n+4*(p-1)) (fivePhysicalTrial p n) := by
  obtain ⟨γ,hγ,hg⟩ := five_common_local_gap hp
  have hε : 0<γ/32 := by positivity
  refine ⟨γ,hγ,?_⟩
  filter_upwards [five_full_average_lower hp hg hε,five_four_average_actual_north hp hε,
    five_triple_average_lower hp hε,five_trial_mem_units_eventually p] with n h5 h4 h3 hu
  refine ⟨hu,?_⟩
  have H := connected_five_signed_lower hp (five_trial_relative p n) (five_trial_physical p n) h5 h4 h3
  linarith

theorem five_width_persistent {p : ℕ} (hp : p=1 ∨ p=2) :
    persistent p 5 := by
  obtain ⟨γ,hγ,htrial⟩ := five_connected_positive_eventually hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 htrial
  intro ht
  obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show 0<γ/2 by positivity)))
  let k := N+K
  let M := 10*(p+1+2*k)
  let n := M-4*(p-1)
  have hpn : 1≤p := by omega
  have hn : N≤n := by dsimp [n,M,k]; omega
  have hm : K≤M := by dsimp [M,k]; omega
  have hdeg : n+4*(p-1)=M := by dsimp [n,M]; omega
  have H := hN n hn
  rw [hdeg] at H
  obtain ⟨x,hx,hzero⟩ := delta5_normalized_null hpn k
  have hx' : x∈units 5 p M := hx
  have hz : connected p M x=0 := hzero
  have hW := five_width_ge_difference hp H.1 hx'
  rw [hz,sub_zero] at hW
  exact (not_lt_of_ge (H.2.trans hW)) (hK M hm)

theorem first_five {p : ℕ} (hp : p=1 ∨ p=2) :
    IsLeast {n | persistent p n} 5 := by
  refine ⟨five_width_persistent hp,?_⟩
  intro n hn
  by_contra! h
  exact hn (below_first (by omega : 1≤p) (by unfold firstOrder; split_ifs <;> omega))

theorem first_order_original {p : ℕ} (hp : 1≤p) :
    IsLeast {n | persistent p n} (firstOrder p) := by
  by_cases h : p≤2
  · have hp' : p=1 ∨ p=2 := by omega
    simpa only [firstOrder,if_pos h] using first_five hp'
  · simpa only [firstOrder,if_neg h] using first_four (by omega : 3≤p)

end
end FQHEResearch.StaticD05.Sector
