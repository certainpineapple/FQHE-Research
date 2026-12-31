import FQHEResearch.StaticD05FiveOrbitFullLower

/-! The physical restricted triple is exactly the actual sorted
north-edge sum. One genuine occupied projection is contractive on
all three internal edges, so the north near bound applies to
every lift before taking elimination minimum. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open Sector
open scoped StaticD04 Topology
noncomputable section

theorem five_triple_restricted (A : Finset (Fin 5)) (hA : A.card=3)
    (p : ℕ) (F : Wave 5) :
    restricted p A F = jointNorthEnergy p (fivePartitionEquiv A hA) F := by
  classical
  let e := fiveTripleEmb A hA
  have hS : Finset.univ.image e=A := by
    ext j
    constructor
    · rintro hj
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
      exact five_triple_mem hA i
    · intro hj
      have hr : j∈Set.range e := by
        dsimp [e]
        rw [fiveTripleEmb,Finset.range_orderEmbOfFin]
        exact hj
      obtain ⟨i,rfl⟩ := hr
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hlt (i j : Fin 3) : e i<e j ↔ i<j := e.lt_iff_lt
  unfold restricted jointNorthEnergy
  conv_lhs => rw [← hS,Finset.sum_image e.injective.injOn]
  simp_rw [Finset.sum_image e.injective.injOn,hlt,five_partition_left]
  change (∑ i : Fin 3,∑ j : Fin 3,if i<j then contact (e i) (e j) p F else 0)=_
  simp [Fin.sum_univ_three,edge,e]

theorem five_orbit_triple_lift_lower {p : ℕ} (hp : p=1 ∨ p=2)
    (A : Finset (Fin 5)) (hA : A∈fivePartitions) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ F∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n),
      actualNorthEnergy p-ε≤restricted p A F := by
  let hc : A.card=3 := (Finset.mem_filter.mp hA).2
  let r := fivePartitionEquiv A hc
  filter_upwards [five_partition_near_tail_lower hp A hA hε] with n hn F hF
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
    rw [← normalized_occupied_wave_contact hp hne (five_axis_unit hc) ha n F]
    exact occupied_internal_contact_le hp hne (five_axis_unit hc) ha n F
  rw [five_triple_restricted A hc]
  exact (hn F hF).2.le.trans hbound

end
end FQHEResearch.StaticD05
