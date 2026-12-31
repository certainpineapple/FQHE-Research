import FQHEResearch.StaticD04FiveExactMinGap

/-! Literal five-body clause of D.19: the eventual width lower
bound approaches the original exact normalized chart delta,
for every fixed p≥1 and all sufficiently large physical M. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD04 Filter
open scoped StaticD04 Topology
noncomputable section

theorem d04_five_exact_liminf {p : ℕ} (hp : 1≤p) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ M : ℕ in atTop, StaticD03.Chart.deltaP (p-1)-ε≤width 5 p M := by
  let γ := StaticD03.Chart.deltaP (p-1)
  have hg (A : Finset (Fin 5)) (hA : A∈fivePartitions) :
      let r := fivePartitionEquiv A (Finset.mem_filter.mp hA).2
      actualNorthEnergy p+γ≤minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r)) := by
    have H := ChartBinding.exact_five_local_minimum_gap (p-1)
      (fivePartitionEquiv A (Finset.mem_filter.mp hA).2)
    rw [show p-1+1=p by omega] at H
    exact H.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 (five_all_connected_eventually hp hg hε)
  filter_upwards [eventually_ge_atTop (N+4*(p-1)+10*(p+1)+2)] with M hM
  let n := M-4*(p-1)
  have hn : N≤n := by dsimp [n]; omega
  have he : n+4*(p-1)=M := by dsimp [n]; omega
  have hT := hN n hn
  rw [he] at hT
  obtain ⟨x,hx,hz⟩:=delta5_all_large_null hp (by omega : 10*(p+1)+2≤M)
  have hW := all_width_ge_difference hT.1 hx
  rw [hz,sub_zero] at hW
  exact hT.2.trans hW

theorem d04_five_exact_delta_pos (p : ℕ) : 0<StaticD03.Chart.deltaP (p-1) :=
  StaticD03.Chart.deltaP_pos _

end
end FQHEResearch.StaticD05.Sector
