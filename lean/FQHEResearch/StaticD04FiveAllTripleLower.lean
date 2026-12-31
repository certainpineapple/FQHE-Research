import FQHEResearch.StaticD04FiveAllOrbitLower
import FQHEResearch.StaticD05FiveOrbitTripleLower

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open Sector
open scoped StaticD04 Topology
noncomputable section

theorem five_orbit_all_triple_lift_lower {p : ℕ}
    (A : Finset (Fin 5)) (hA : A∈fivePartitions) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ F∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n),
      actualNorthEnergy p-ε≤restricted p A F := by
  let hc : A.card=3 := (Finset.mem_filter.mp hA).2
  let r := fivePartitionEquiv A hc
  filter_upwards [five_partition_all_near_tail_lower A hA hε] with n hn F hF
  let G := normalizedOccupiedWave (fiveAxis A) n F
  have hbound : jointNorthEnergy p r G≤jointNorthEnergy p r F := by
    unfold jointNorthEnergy
    apply Finset.sum_le_sum
    intro k hk
    have hi : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
    have hne : clusterLeft r (edge k).1≠clusterLeft r (edge k).2 :=
      fun h=>edge_ne k (hi h)
    have ha : fiveAxis A (clusterLeft r (edge k).1)=fiveAxis A (clusterLeft r (edge k).2) :=
      five_partition_axis_left A hc _ _
    rw [← normalized_occupied_wave_all_contact hne (five_axis_unit hc) ha n F]
    exact occupied_all_internal_contact_le hne (five_axis_unit hc) ha n F
  rw [five_triple_restricted A hc]
  exact (hn F hF).2.le.trans hbound


end
end FQHEResearch.StaticD05
