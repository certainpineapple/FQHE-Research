import FQHEResearch.StaticD04TKFiveSharpGram
import FQHEResearch.StaticD04FiveExactMinGap
import FQHEResearch.StaticD07Errors

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open Sector
open scoped StaticD04 Topology
noncomputable section

theorem tk_partition_tail_lower {n : ℕ} (hn : 9≤n)
    (A : Labels 5) (hA : A∈fivePartitions) {F : Wave 5}
    (hF : F∈Lifts (n+4) (fivePacketOrbit 1 n)) :
    let r := fivePartitionEquiv A (Finset.mem_filter.mp hA).2
    let G := normalizedOccupiedWave (fiveAxis A) n F
    actualNorthEnergy 2+Chart.deltaP 1-90*a (2/3:ℝ) 9 10 n≤
      jointNorthEnergy 2 r G+jointSouthEnergy 2 r G ∧
    actualNorthEnergy 2-90*a (2/3:ℝ) 9 10 n≤jointNorthEnergy 2 r G := by
  let hc : A.card=3 := (Finset.mem_filter.mp hA).2
  let r := fivePartitionEquiv A hc
  let G := normalizedOccupiedWave (fiveAxis A) n F
  let K := (fiveShuffle A^(2-1))⁻¹ • G
  have hdeg : Degree (4*(2-1)) G :=
    normalized_occupied_wave_degree _ n _ (fun b=>(hF.2 b).grade)
  have hkdeg := five_phase_degrees A 2 hdeg
  have hclose : ‖K (fun _=>false)-jointLocalInput 2 r‖≤a (2/3:ℝ) 9 10 n := by
    rw [show ‖K (fun _=>false)-jointLocalInput 2 r‖=
      ‖G (fun _=>false)-fiveLocalInput A 1‖ from five_phase_distance A hc 2 G]
    change ‖normalizedOccupiedTail (fiveAxis A) n (F (fun _=>false))-fiveLocalInput A 1‖≤_
    rw [hF.1]
    refine (five_orbit_normalized_tail_error hA (by omega : 4*1≤n)).trans ?_
    unfold a
    norm_num
    exact eta_degree_mono (ρ:=2/3) (by norm_num) (D:=4) (E:=9) (by norm_num) n
  have H := tk_near_product_quantitative r hkdeg (a_nonneg (by norm_num)) hclose
  rw [← ChartBinding.exact_five_local_minimum_gap 1 r,
    show jointNorthEnergy 2 r K=jointNorthEnergy 2 r G from five_phase_all_joint_north A hc G,
    show jointSouthEnergy 2 r K=jointSouthEnergy 2 r G from five_phase_all_joint_south A hc G] at H
  exact H


end
end FQHEResearch.StaticD05
