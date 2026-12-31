import FQHEResearch.StaticD05FiveFullContactGram
import FQHEResearch.StaticD05FiveFixedContainedTriple

/-! A positive common gap across the ten physical local partitions,
by finite minimum, and uniform eventual lower bounds for arbitrary
lifts of the unnormalized signed orbit. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial Filter
open Sector
open scoped StaticD04 Topology
noncomputable section

private theorem positive_finset_floor {T : Type*} (S : Finset T) (f : T→ℝ)
    (hf : ∀ a∈S,0<f a) : ∃ δ : ℝ,0<δ ∧ ∀ a∈S,δ≤f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert a S ha ih =>
    obtain ⟨δ,hδ,hb⟩ := ih (fun i hi=>hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min (f a) δ,lt_min (hf a (Finset.mem_insert_self _ _)) hδ,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hb i hi)

theorem five_common_local_gap {p : ℕ} (hp : p=1 ∨ p=2) :
    ∃ γ : ℝ,0<γ ∧ ∀ A (hA : A∈fivePartitions),
      let r := fivePartitionEquiv A (Finset.mem_filter.mp hA).2
      actualNorthEnergy p+γ≤minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r)) := by
  classical
  let f : Finset (Fin 5)→ℝ := fun A=>if hA : A∈fivePartitions then
    let r := fivePartitionEquiv A (Finset.mem_filter.mp hA).2
    minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r))-actualNorthEnergy p
    else 1
  have hf (A : Finset (Fin 5)) (hA : A∈fivePartitions) : 0<f A := by
    let r := fivePartitionEquiv A (Finset.mem_filter.mp hA).2
    obtain ⟨δ,hδ,hb⟩ := actual_joint_uniform_gap hp r
    have hmin := le_minimum (actual_joint_fixed_nonempty p r) hb
    dsimp [f]
    rw [dif_pos hA]
    change 0<minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r))-actualNorthEnergy p
    change actualNorthEnergy p+δ≤_ at hmin
    linarith
  obtain ⟨γ,hγ,hb⟩ := positive_finset_floor fivePartitions f hf
  refine ⟨γ,hγ,fun A hA=>?_⟩
  have H := hb A hA
  dsimp [f] at H
  rw [dif_pos hA] at H
  dsimp only
  linarith

theorem five_orbit_full_lift_lower {p : ℕ} (hp : p=1 ∨ p=2)
    {γ : ℝ} (hg : ∀ A (hA : A∈fivePartitions),
      let r := fivePartitionEquiv A (Finset.mem_filter.mp hA).2
      actualNorthEnergy p+γ≤minimum (jointActualEnergy p r) (actualJointFixed p r (jointLocalInput p r)))
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ F∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n),
      10*(actualNorthEnergy p+γ-ε)≤
        (1+10*eta (2/3:ℝ) (4*(p-1)+5+2) n)*restricted p Finset.univ F := by
  have htail : ∀ᶠ n : ℕ in atTop, ∀ A∈fivePartitions,
      ∀ F∈Lifts (n+4*(p-1)) (fivePacketOrbit (p-1) n),
      actualNorthEnergy p+γ-ε≤
        ∑ e ∈ fiveInternal A,contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F) := by
    apply (eventually_all_finset _).mpr
    intro A hA
    filter_upwards [five_partition_near_tail_lower hp A hA hε] with n hn F hF
    rw [five_internal_contact_split A (Finset.mem_filter.mp hA).2]
    have H := (hn F hF).1
    have hb := hg A hA
    exact le_trans (sub_le_sub_right hb ε) H.le
  filter_upwards [htail,eventually_ge_atTop (4*(p-1)+5+2)] with n hn hn' F hF
  have H := Finset.sum_le_sum (fun A hA=>hn A hA F hF)
  rw [Finset.sum_const,five_partition_card,nsmul_eq_mul] at H
  exact H.trans (five_full_contact_gram hp hn' hF)

end
end FQHEResearch.StaticD05
