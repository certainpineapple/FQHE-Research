import FQHEResearch.StaticD04TKFiveFullLower

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open Sector
open scoped StaticD04 Topology
noncomputable section

theorem tk_triple_orbit_bound {n : ℕ} (hn : 9≤n)
    (T : Labels 5) (hT : T∈fivePartitions) {Y : Wave 5}
    (hY : Y∈Lifts (n+4) (fivePacketOrbit 1 n)) :
    actualNorthEnergy 2-90*a (2/3:ℝ) 9 10 n≤restricted 2 T Y := by
  let hc : T.card=3 := (Finset.mem_filter.mp hT).2
  let r := fivePartitionEquiv T hc
  let G := normalizedOccupiedWave (fiveAxis T) n Y
  have hb : jointNorthEnergy 2 r G≤jointNorthEnergy 2 r Y := by
    unfold jointNorthEnergy
    apply Finset.sum_le_sum
    intro k hk
    have hi : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
    have hne : clusterLeft r (edge k).1≠clusterLeft r (edge k).2 :=
      fun h=>edge_ne k (hi h)
    have hv : fiveAxis T (clusterLeft r (edge k).1)=fiveAxis T (clusterLeft r (edge k).2) :=
      five_partition_axis_left T hc _ _
    rw [← normalized_occupied_wave_all_contact hne (five_axis_unit hc) hv n Y]
    exact occupied_all_internal_contact_le hne (five_axis_unit hc) hv n Y
  have H := (tk_partition_tail_lower hn T hT hY).2.trans hb
  rw [← five_triple_restricted T hc] at H
  exact H

end
end FQHEResearch.StaticD05
