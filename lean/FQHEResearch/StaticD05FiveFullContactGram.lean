import FQHEResearch.StaticD05FivePartitionContactMass
import FQHEResearch.StaticD05FivePartitionNearTail

/-! Sum the exact projection Gram bounds over sorted physical
edges. The order of finite sums is exchanged over the actual
incidence relation, so no edge is counted twice within a partition. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open Sector
noncomputable section

theorem five_restricted_full_pairs (p : ℕ) (F : Wave 5) :
    restricted p (Finset.univ : Labels 5) F =
      ∑ e ∈ fivePairSet,contact e.1 e.2 p F := by
  unfold restricted fivePairSet
  rw [Finset.sum_filter]
  exact (Fintype.sum_prod_type (fun e : Fin 5×Fin 5=>if e.1<e.2 then contact e.1 e.2 p F else 0)).symm

theorem five_internal_incidence_sum (p n : ℕ) (F : Wave 5) :
    (∑ A ∈ fivePartitions,∑ e ∈ fiveInternal A,
      contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F)) =
    ∑ e ∈ fivePairSet,∑ A ∈ fiveAxisSet e,
      contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F) := by
  classical
  have hI (A : Finset (Fin 5)) : fiveInternal A⊆fivePairSet := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
  have heq (A : Finset (Fin 5)) :
    fiveInternal A = fivePairSet.filter (fun e=>e∈fiveInternal A) := by
    ext e
    exact ⟨fun h=>Finset.mem_filter.mpr ⟨hI A h,h⟩,fun h=>(Finset.mem_filter.mp h).2⟩
  calc
    _ = ∑ A ∈ fivePartitions,∑ e ∈ fivePairSet,
        if e∈fiveInternal A then contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F) else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      calc
        _ = ∑ e ∈ fivePairSet.filter (fun e=>e∈fiveInternal A),
            contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F) :=
          congrArg (fun T : Finset (Fin 5×Fin 5)=>∑ e ∈ T,
            contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F)) (heq A)
        _ = _ := Finset.sum_filter _ _
    _ = _ := by
      rw [Finset.sum_comm]
      unfold fiveAxisSet
      simp only [Finset.sum_filter]

theorem five_full_contact_gram {p M n : ℕ} (hp : p=1 ∨ p=2)
    (hn : M+5+2≤n) {x : P 5} {F : Wave 5} (hF : F∈Lifts (n+M) x) :
    (∑ A ∈ fivePartitions,∑ e ∈ fiveInternal A,
      contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F))≤
      (1+10*eta (2/3:ℝ) (M+5+2) n)*restricted p Finset.univ F := by
  rw [five_internal_incidence_sum,five_restricted_full_pairs,Finset.mul_sum]
  exact Finset.sum_le_sum fun e he=>five_pair_axis_mass hp hn e he hF

end
end FQHEResearch.StaticD05
