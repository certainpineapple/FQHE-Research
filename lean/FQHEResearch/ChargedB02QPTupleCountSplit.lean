import FQHEResearch.ChargedB02QPTripleProjectionRecurrence
import FQHEResearch.ChargedB02QPGroupAllocation

namespace FQHEResearch
open scoped BigOperators

/-- High-row count of the actual ordered tensor labels. This is used
on arbitrary alternating tensors, not just a single permutation. -/
noncomputable def chargedQPTupleHighCount {I : Type*} {s : ℕ}
    (high : I→Bool) (r : Fin s→I) : ℕ :=
  ∑ i : Fin s,if high (r i) then 1 else 0

theorem chargedQPTupleHighCount_cons {I : Type*} {s : ℕ}
    (high : I→Bool) (i : I) (r : Fin s→I) :
    chargedQPTupleHighCount high (Fin.cons i r)=
      (if high i then 1 else 0)+chargedQPTupleHighCount high r := by
  simp only [chargedQPTupleHighCount,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem chargedQPTupleHighCount_triple {I : Type*} {q : ℕ}
    (high : I→Bool) (i j k : I) (u : Fin q→I) :
    chargedQPTupleHighCount high (Fin.cons i (Fin.cons j (Fin.cons k u)))=
      (if high i then 1 else 0)+(if high j then 1 else 0)+(if high k then 1 else 0)+
        chargedQPTupleHighCount high u := by
  simp only [chargedQPTupleHighCount_cons]
  omega

noncomputable def chargedQPLowLabels (I : Type*) [Fintype I] (high : I→Bool) : Finset I :=
  Finset.univ.filter (fun i=>high i=false)

noncomputable def chargedQPHighLabels (I : Type*) [Fintype I] (high : I→Bool) : Finset I :=
  Finset.univ.filter (fun i=>high i=true)

theorem chargedQPLabels_partition {I : Type*} [Fintype I] [DecidableEq I] (high : I→Bool) :
    Disjoint (chargedQPLowLabels I high) (chargedQPHighLabels I high) ∧
    chargedQPLowLabels I high∪chargedQPHighLabels I high=Finset.univ := by
  classical
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [chargedQPLowLabels,chargedQPHighLabels,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
    rw [hi] at hj
    contradiction
  · ext i
    cases e : high i <;> simp [chargedQPLowLabels,chargedQPHighLabels,e]

noncomputable def chargedQPTripleCube {I : Type*} {R : Type*} [AddCommMonoid R]
    (L₀ L₁ L₂ : Finset I) (K : I→I→I→R) : R :=
  ∑ k∈L₂,∑ j∈L₁,∑ i∈L₀,K i j k

/-- Exact eight-block split of every actual head assignment, including
the three one-high and three two-high placements. -/
theorem chargedQPTripleCube_split {I : Type*} [Fintype I] {R : Type*} [CommRing R]
    (high : I→Bool) (K : I→I→I→R) :
    let L := chargedQPLowLabels I high
    let U := chargedQPHighLabels I high
    chargedQPTripleCube Finset.univ Finset.univ Finset.univ K =
      chargedQPTripleCube L L L K+
      chargedQPTripleCube U L L K+
      chargedQPTripleCube L U L K+
      chargedQPTripleCube L L U K+
      chargedQPTripleCube U U L K+
      chargedQPTripleCube U L U K+
      chargedQPTripleCube L U U K+
      chargedQPTripleCube U U U K := by
  classical
  dsimp only
  obtain ⟨hd,hu⟩ := chargedQPLabels_partition high
  rw [←hu]
  simp only [chargedQPTripleCube,Finset.sum_union hd,Finset.sum_add_distrib]
  ring

/-- Removing a given three-label prefix preserves genuine all-slot
alternation of the remaining coefficient tensor. -/
theorem chargedQPTripleSlice_alt {I : Type*} {q : ℕ}
    (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (i j k : I) :
    chargedTensorAlt (fun u : Fin q→I=>T (Fin.cons i (Fin.cons j (Fin.cons k u)))) :=
  chargedTensorAlt_slice _ (chargedTensorAlt_slice _ (chargedTensorAlt_slice T hAlt i) j) k

/-- The exact count invariant used for the deficient-high induction.
If all coefficients with count≥h vanish, a prefix that consumes at
least r high labels leaves a suffix with cutoff h−r. -/
theorem chargedQPTripleSlice_highDeficit {I : Type*} {q : ℕ}
    (high : I→Bool) (T : (Fin (q+3)→I)→ℂ) (h r : ℕ)
    (hT : ∀ v,h≤chargedQPTupleHighCount high v→T v=0)
    (i j k : I) (hrh : r≤h)
    (hr : r≤(if high i then 1 else 0)+(if high j then 1 else 0)+(if high k then 1 else 0))
    (u : Fin q→I) (hu : h-r≤chargedQPTupleHighCount high u) :
    T (Fin.cons i (Fin.cons j (Fin.cons k u)))=0 := by
  apply hT
  rw [chargedQPTupleHighCount_triple]
  omega

end FQHEResearch
