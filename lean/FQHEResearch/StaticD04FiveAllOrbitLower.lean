import FQHEResearch.StaticD04FiveAllNearTail
import FQHEResearch.StaticD04FiveAllContactGram
import FQHEResearch.StaticD05FiveOrbitFullLower

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open Sector
open scoped StaticD04 Topology
noncomputable section

theorem five_orbit_all_full_lift_lower {p : ℕ}
    {γ : ℝ} (hg : ∀ A (hA : A∈fivePartitions),
      let r := fivePartitionEquiv A (Finset.mem_filter.mp hA).2
      actualNorthEnergy p+γ≤minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r)))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ F∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n),
      10*(actualNorthEnergy p+γ-ε)≤
        (1+10*eta (2/3:ℝ) (4*(p-1)+5) n)*restricted p Finset.univ F := by
  have htail : ∀ᶠ n : ℕ in atTop, ∀ A∈fivePartitions,
      ∀ F∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n),
      actualNorthEnergy p+γ-ε≤
        ∑ e ∈ fiveInternal A,contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F) := by
    apply (eventually_all_finset _).mpr
    intro A hA
    filter_upwards [five_partition_all_near_tail_lower A hA hε] with n hn F hF
    rw [five_internal_contact_split A (Finset.mem_filter.mp hA).2]
    have H := (hn F hF).1
    have hb := hg A hA
    exact le_trans (sub_le_sub_right hb ε) H.le
  filter_upwards [htail,eventually_ge_atTop (4*(p-1)+5)] with n hn hn' F hF
  have H := Finset.sum_le_sum (fun A hA=>hn A hA F hF)
  rw [Finset.sum_const,five_partition_card,nsmul_eq_mul] at H
  exact H.trans (five_full_all_contact_gram hn' hF)


end
end FQHEResearch.StaticD05
