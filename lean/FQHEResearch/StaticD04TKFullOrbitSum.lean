import FQHEResearch.StaticD04TKFiveSharpGram
import FQHEResearch.StaticD04FiveExactMinGap
import FQHEResearch.StaticD07Errors
import FQHEResearch.StaticD04TKPartitionTailLower

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open Sector
open scoped StaticD04 Topology
noncomputable section

theorem tk_full_orbit_sum_bound {n : ℕ} (hn : 9≤n) {Y : Wave 5}
    (hY : Y∈Lifts (n+4) (fivePacketOrbit 1 n)) :
    10*(actualNorthEnergy 2+Chart.deltaP 1-90*a (2/3:ℝ) 9 10 n)≤
      (1+a (2/3:ℝ) 9 10 n)*restricted 2 Finset.univ Y := by
  have hsum (T : Labels 5) (hT : T∈fivePartitions) :
      actualNorthEnergy 2+Chart.deltaP 1-90*a (2/3:ℝ) 9 10 n≤
        ∑ e∈fiveInternal T,contact e.1 e.2 2 (normalizedOccupiedWave (fiveAxis T) n Y) := by
    rw [five_internal_contact_split T (Finset.mem_filter.mp hT).2]
    exact (tk_partition_tail_lower hn T hT hY).1
  have H := (Finset.sum_le_sum hsum).trans (five_tk_full_contact_gram hn hY)
  rw [Finset.sum_const,five_partition_card,nsmul_eq_mul] at H
  exact H

end
end FQHEResearch.StaticD05
