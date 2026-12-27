import FQHEResearch.ChargedB02QPTupleCountSplit

namespace FQHEResearch
open scoped BigOperators

/-- The literal finite coefficient tensor expansion of the physical
ordered row product, without restriction on the row degree. -/
noncomputable def chargedQPProjectOnList {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→Polynomial ℂ) (T : (Fin (q+1)→I)→ℂ) (l : List (Fin (q+1)))
    (H : MvPolynomial (Fin (q+1)) ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  ∑ r : Fin (q+1)→I,MvPolynomial.C (T r)*chargedQPSecondRowsApply A B C r l H

noncomputable def chargedQPTripleHeadValue {I : Type*} {q : ℕ}
    (A B C : I→Polynomial ℂ) (w : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ)
    (i j k : I) : MvPolynomial (Fin q) ℂ :=
  chargedTripleExtract q w
    (chargedSecondRowAt 0 (A i) (B i) (C i)
        (chargedSecondRowAt 1 (A j) (B j) (C j)
          (chargedSecondRowAt 2 (A k) (B k) (C k) H)))

theorem chargedQPProjectOnList_zeroTensor {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→Polynomial ℂ) (l : List (Fin (q+1)))
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedQPProjectOnList A B C (0 : (Fin (q+1)→I)→ℂ) l H=0 := by
  simp [chargedQPProjectOnList]

/-- Fubini for the actual head cube and the physical suffix projection.
This is the exact reindexing needed to apply induction on each prefix
slice, or cancel all the low-prefix allocations together. -/
theorem chargedQPProjectOnList_cube_fubini {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→Polynomial ℂ) (T : (Fin (q+4)→I)→ℂ) (l : List (Fin (q+1)))
    (L₀ L₁ L₂ : Finset I) (K : I→I→I→MvPolynomial (Fin (q+1)) ℂ) :
    (∑ k∈L₂,∑ j∈L₁,∑ i∈L₀,chargedQPProjectOnList A B C
      (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u)))) l (K i j k)) =
      ∑ u : Fin (q+1)→I,chargedQPSecondRowsApply A B C u l
        (∑ k∈L₂,∑ j∈L₁,∑ i∈L₀,MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*K i j k) := by
  classical
  let G : I→I→I→(Fin (q+1)→I)→MvPolynomial (Fin (q+1)) ℂ := fun i j k u=>
    MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*
      chargedQPSecondRowsApply A B C u l (K i j k)
  simp only [chargedQPProjectOnList,chargedQPSecondRowsApply_sum,chargedQPSecondRowsApply_Cmul]
  change (∑ k∈L₂,∑ j∈L₁,∑ i∈L₀,∑ u : Fin (q+1)→I,G i j k u)=
    ∑ u : Fin (q+1)→I,∑ k∈L₂,∑ j∈L₁,∑ i∈L₀,G i j k u
  calc
    _ = ∑ k∈L₂,∑ j∈L₁,∑ u : Fin (q+1)→I,∑ i∈L₀,G i j k u := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm
    _ = ∑ k∈L₂,∑ u : Fin (q+1)→I,∑ j∈L₁,∑ i∈L₀,G i j k u := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The head trimer is extracted first, with the actual remaining
physical projection on each fixed prefix tensor and head value. -/
theorem chargedQPProjectOnList_triple {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→Polynomial ℂ) (T : (Fin (q+4)→I)→ℂ)
    (l : List (Fin (q+1))) (w : ℂ) (H : MvPolynomial (Fin (q+4)) ℂ) :
    chargedTripleExtract (q+1) w
      (chargedQPProjectOnList A B C T
        (l.map (fun i : Fin (q+1)=>i.succ.succ.succ)++[0,1,2]) H)=
    chargedQPTripleCube Finset.univ Finset.univ Finset.univ (fun i j k=>
      chargedQPProjectOnList A B C (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u))))
        l (chargedQPTripleHeadValue A B C w H i j k)) := by
  unfold chargedQPProjectOnList
  rw [chargedQPProjection_triple_recurrence_of_list]
  unfold chargedQPTripleCube chargedQPTripleHeadValue
  exact (chargedQPProjectOnList_cube_fubini A B C T l Finset.univ Finset.univ Finset.univ
    (chargedQPTripleHeadValue A B C w H)).symm

/-- Exact cancellation of the entire zero-high head cube, after all
outside physical row operators are retained. H is arbitrary. -/
theorem chargedQPProjectOnList_lowCube_zero {I : Type*} [Fintype I] {q : ℕ}
    (A B C : I→Polynomial ℂ) (T : (Fin (q+4)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (l : List (Fin (q+1))) (L : Finset I) (hL : ∀ i∈L,C i=0) (w : ℂ)
    (H : MvPolynomial (Fin (q+4)) ℂ) :
    chargedQPTripleCube L L L (fun i j k=>
      chargedQPProjectOnList A B C (fun u=>T (Fin.cons i (Fin.cons j (Fin.cons k u))))
        l (chargedQPTripleHeadValue A B C w ((chargedTripleLocalDelta (q+1))^2*H) i j k))=0 := by
  unfold chargedQPTripleCube
  rw [chargedQPProjectOnList_cube_fubini]
  have hzero (u : Fin (q+1)→I) :
      (∑ k∈L,∑ j∈L,∑ i∈L,MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*
        chargedQPTripleHeadValue A B C w ((chargedTripleLocalDelta (q+1))^2*H) i j k)=0 := by
    have he := chargedQPHeadTripleSum_noHigh L T hAlt u A B w H
    unfold chargedQPHeadTripleSum at he
    calc
      _ = _ := ?_
      _ = 0 := he
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    simp only [chargedQPTripleHeadValue,hL i hi,hL j hj,hL k hk]
  simp only [hzero]
  change (∑ u : Fin (q+1)→I,chargedQPSecondRowsLinear A B C u l 0)=0
  simp only [map_zero,Finset.sum_const_zero]

end FQHEResearch
