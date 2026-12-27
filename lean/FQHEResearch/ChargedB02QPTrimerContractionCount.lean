import FQHEResearch.ChargedB02QPTrimerDeficitInduction

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- The three one-high positions in the exact eight-block cube
are precisely the previously proved signed one-high tensor sum. -/
theorem chargedQPOneHighTripleSum_of_cubes {I : Type*} {q t : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (K : I→I→I→MvPolynomial (Fin t) ℂ) :
    let G := fun i j k=>MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*K i j k
    chargedQPTripleCube U L L G+chargedQPTripleCube L U L G+chargedQPTripleCube L L U G=
      chargedQPOneHighTripleSum L U T u K := by
  classical
  dsimp only
  let G : I→I→I→MvPolynomial (Fin t) ℂ :=
    fun i j k=>MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*K i j k
  change chargedQPTripleCube U L L G+chargedQPTripleCube L U L G+chargedQPTripleCube L L U G=_
  have h₀ : chargedQPTripleCube U L L G=
      ∑ k∈U,∑ j∈L,∑ i∈L,G k i j := by
    unfold chargedQPTripleCube
    calc
      _ = ∑ j∈L,∑ k∈U,∑ i∈L,G k i j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have h₁ : chargedQPTripleCube L U L G=
      ∑ k∈U,∑ j∈L,∑ i∈L,G i k j := by
    unfold chargedQPTripleCube
    exact Finset.sum_comm
  rw [h₀,h₁,chargedQPTripleCube,chargedQPOneHighTripleSum_ordered L U T hAlt u K]
  change (∑ k∈U,∑ j∈L,∑ i∈L,G k i j)+(∑ k∈U,∑ j∈L,∑ i∈L,G i k j)+
    (∑ k∈U,∑ j∈L,∑ i∈L,G i j k)=
      ∑ k∈U,∑ j∈L,∑ i∈L,(G i j k+G i k j+G k i j)
  simp only [Finset.sum_add_distrib]
  ring

/-- The actual contracted tensor has the same antisymmetry in all
remaining electrons. -/
theorem chargedQPTrimerContraction_alt {I : Type*} {q : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T)
    (A B C : I→ℂ[X]) (w : ℂ) :
    chargedTensorAlt (fun u : Fin q→I=>chargedQPTrimerContraction L U T u A B C w) := by
  classical
  intro u l r hne
  simp only [chargedQPTrimerContraction,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have h := chargedQPTripleSlice_alt T hAlt i j k u l r hne
  change T (Fin.cons i (Fin.cons j (Fin.cons k (u ∘ Equiv.swap l r))))=
    -T (Fin.cons i (Fin.cons j (Fin.cons k u))) at h
  rw [h]
  ring

/-- Exact h-high support becomes h−1 after the genuine one-high
trimer contraction. -/
theorem chargedQPTrimerContraction_count {I : Type*} [Fintype I] {q : ℕ}
    (high : I→Bool) (h : ℕ) (T : (Fin (q+3)→I)→ℂ)
    (hT : ∀ v,chargedQPTupleHighCount high v≠h+1→T v=0)
    (A B C : I→ℂ[X]) (w : ℂ) (u : Fin q→I)
    (hu : chargedQPTupleHighCount high u≠h) :
    chargedQPTrimerContraction (chargedQPLowLabels I high) (chargedQPHighLabels I high) T u A B C w=0 := by
  classical
  unfold chargedQPTrimerContraction
  apply Finset.sum_eq_zero
  intro k hk
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : high i=false := (Finset.mem_filter.mp hi).2
  have hj' : high j=false := (Finset.mem_filter.mp hj).2
  have hk' : high k=true := (Finset.mem_filter.mp hk).2
  have hz : T (Fin.cons i (Fin.cons j (Fin.cons k u)))=0 := by
    apply hT
    rw [chargedQPTupleHighCount_triple]
    simp only [hi',hj',hk',Bool.false_eq_true,if_false,if_true,add_zero,zero_add]
    omega
  simp only [hz,zero_mul]

end FQHEResearch
