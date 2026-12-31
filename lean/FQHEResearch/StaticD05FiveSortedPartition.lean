import FQHEResearch.StaticD05ClusterTensorNorm

/-! The canonical sorted labels of the triple and pair, and their
actual disjoint partition equivalence. -/
namespace FQHEResearch.StaticD05
noncomputable section

private theorem five_complement_card {A : Finset (Fin 5)} (hA : A.card=3) :
    (Aᶜ).card=2 := by rw [Finset.card_compl,hA] <;> norm_num

def fiveTripleEmb (A : Finset (Fin 5)) (hA : A.card=3) : Fin 3 ↪o Fin 5 :=
  A.orderEmbOfFin hA

def fiveDimerEmb (A : Finset (Fin 5)) (hA : A.card=3) : Fin 2 ↪o Fin 5 :=
  (Aᶜ).orderEmbOfFin (five_complement_card hA)

theorem five_triple_mem {A : Finset (Fin 5)} (hA : A.card=3) (i : Fin 3) :
    fiveTripleEmb A hA i ∈ A := Finset.orderEmbOfFin_mem _ _ _

theorem five_dimer_not_mem {A : Finset (Fin 5)} (hA : A.card=3) (i : Fin 2) :
    fiveDimerEmb A hA i ∉ A := Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ _)

private theorem five_partition_bijective (A : Finset (Fin 5)) (hA : A.card=3) :
    Function.Bijective (Sum.elim (fiveTripleEmb A hA) (fiveDimerEmb A hA)) := by
  constructor
  · intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl ((fiveTripleEmb A hA).injective h)
      | inr j =>
        change fiveTripleEmb A hA i = fiveDimerEmb A hA j at h
        exact False.elim (five_dimer_not_mem hA j (h ▸ five_triple_mem hA i))
    | inr i =>
      cases j with
      | inl j =>
        change fiveDimerEmb A hA i = fiveTripleEmb A hA j at h
        exact False.elim (five_dimer_not_mem hA i (h.symm ▸ five_triple_mem hA j))
      | inr j => exact congrArg Sum.inr ((fiveDimerEmb A hA).injective h)
  · intro i
    by_cases hi : i∈A
    · have h : i ∈ Set.range (fiveTripleEmb A hA) := by
        rw [fiveTripleEmb,Finset.range_orderEmbOfFin]
        exact hi
      obtain ⟨j,hj⟩ := h
      exact ⟨Sum.inl j,hj⟩
    · have h : i ∈ Set.range (fiveDimerEmb A hA) := by
        rw [fiveDimerEmb,Finset.range_orderEmbOfFin]
        exact Finset.mem_compl.mpr hi
      obtain ⟨j,hj⟩ := h
      exact ⟨Sum.inr j,hj⟩

def fivePartitionEquiv (A : Finset (Fin 5)) (hA : A.card=3) :
    Fin 3 ⊕ Fin 2 ≃ Fin 5 :=
  Equiv.ofBijective _ (five_partition_bijective A hA)

theorem five_partition_left (A : Finset (Fin 5)) (hA : A.card=3) :
    clusterLeft (fivePartitionEquiv A hA) = fiveTripleEmb A hA := rfl

theorem five_partition_right (A : Finset (Fin 5)) (hA : A.card=3) :
    clusterRight (fivePartitionEquiv A hA) = fiveDimerEmb A hA := rfl

theorem five_partition_axis_left (A : Finset (Fin 5)) (hA : A.card=3) (i j : Fin 3) :
    fiveAxis A (clusterLeft (fivePartitionEquiv A hA) i) =
      fiveAxis A (clusterLeft (fivePartitionEquiv A hA) j) := by
  rw [five_partition_left]
  simp [fiveAxis,rawFiveAxis,five_triple_mem hA]

theorem five_partition_axis_right (A : Finset (Fin 5)) (hA : A.card=3) (i j : Fin 2) :
    fiveAxis A (clusterRight (fivePartitionEquiv A hA) i) =
      fiveAxis A (clusterRight (fivePartitionEquiv A hA) j) := by
  rw [five_partition_right]
  simp [fiveAxis,rawFiveAxis,five_dimer_not_mem hA]

end
end FQHEResearch.StaticD05
