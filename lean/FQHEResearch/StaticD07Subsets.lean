import FQHEResearch.StaticD07Cases

/-! Subsets of size at least two in (D.14) and the exact cancellation in (D.18). -/

namespace FQHEResearch.StaticD07.Split

abbrev Part (t : Split) := Finset (Fin t.size)

def subsets (t : Split) : Finset t.Part :=
  (Finset.univ : Finset (Fin t.size)).powerset.filter fun I => 2 ≤ I.card

def sign (t : Split) (I : t.Part) : ℤ := (-1)^(t.size-I.card)

def cancel (t : Split) (A : t.Part) : Prop :=
  (∑ I ∈ t.subsets, t.sign I * (if A ⊆ I then 1 else 0)) = 0

instance (t : Split) (A : t.Part) : Decidable (t.cancel A) := by
  unfold cancel
  infer_instance

theorem subsets_card (t : Split) : t.subsets.card = t.count := by
  cases t <;> decide +kernel

theorem top_mem (t : Split) : Finset.univ ∈ t.subsets := by cases t <;> decide +kernel

theorem sign_top (t : Split) : t.sign Finset.univ = 1 := by simp [sign]

set_option maxHeartbeats 1200000 in
theorem cancellation (t : Split) :
    ∀ A ∈ (Finset.univ : Finset (Fin t.size)).powerset, A.card+2 = t.size → t.cancel A := by
  cases t <;> decide +kernel

noncomputable section

def connected (t : Split) (e : t.Part → ℝ) : ℝ :=
  ∑ I ∈ t.subsets, (t.sign I : ℝ) * e I

/-- An ordered allocation of the two clusters. In the four-body problem
the equal-weight average of both orientations has the same alternating sum. -/
def localEnergy {t : Split} (A : t.Part) (alone both : ℝ) (I : t.Part) : ℝ :=
  if I = Finset.univ then both else if A ⊆ I then alone else 0

theorem local_sum {t : Split} (A : t.Part) (hA : A.card+2 = t.size) (e f : ℝ) :
    t.connected (localEnergy (t := t) A e f) = f-e := by
  have hc := t.cancellation A (Finset.mem_powerset.mpr (Finset.subset_univ _)) hA
  have hz : (∑ I ∈ t.subsets, (t.sign I : ℝ) * if A ⊆ I then (1:ℝ) else 0) = 0 := by
    simpa only [cancel, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero]
      using congrArg (Int.cast (R := ℝ)) hc
  have h (I : t.Part) : (t.sign I : ℝ) * localEnergy (t := t) A e f I =
      (t.sign I : ℝ) * (if A ⊆ I then 1 else 0) * e +
      (if I = Finset.univ then f-e else 0) := by
    by_cases hi : I = Finset.univ
    · simp [localEnergy, hi, sign_top]
    · simp only [localEnergy, if_neg hi, add_zero]
      split_ifs <;> ring
  rw [connected]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hz, zero_mul, zero_add]
  simp [top_mem]

end
end FQHEResearch.StaticD07.Split
