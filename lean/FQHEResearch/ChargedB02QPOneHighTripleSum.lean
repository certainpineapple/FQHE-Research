import FQHEResearch.ChargedB02QPHeadTripleAntisym

namespace FQHEResearch
open scoped BigOperators

/-- The exact ordered sum of all three possible locations of one high
row. The coefficient tensor is written with the high row last; the
signs are the two adjacent-transposition signs in the other locations. -/
noncomputable def chargedQPOneHighTripleSum {I : Type*} {q t : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (u : Fin q→I)
    (K : I→I→I→MvPolynomial (Fin t) ℂ) : MvPolynomial (Fin t) ℂ :=
  ∑ k∈U,∑ j∈L,∑ i∈L,
    MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*
      (K i j k-K i k j+K k i j)

theorem chargedQPOneHighTripleSum_ordered {I : Type*} {q t : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (K : I→I→I→MvPolynomial (Fin t) ℂ) :
    chargedQPOneHighTripleSum L U T u K =
      ∑ k∈U,∑ j∈L,∑ i∈L,
        (MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*K i j k+
         MvPolynomial.C (T (Fin.cons i (Fin.cons k (Fin.cons j u))))*K i k j+
         MvPolynomial.C (T (Fin.cons k (Fin.cons i (Fin.cons j u))))*K k i j) := by
  classical
  unfold chargedQPOneHighTripleSum
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have h12 := chargedTensorAlt_to_head (fun v=>T (Fin.cons i v))
    (chargedTensorAlt_slice T hAlt i) k j u
  have h01 := chargedTensorAlt_to_head T hAlt k i (Fin.cons j u)
  change T (Fin.cons i (Fin.cons k (Fin.cons j u))) =
      -T (Fin.cons i (Fin.cons j (Fin.cons k u))) at h12
  rw [h01,h12]
  simp only [map_neg,neg_neg]
  ring

/-- Exactly twice the one-high sum equals the sum using the verified
six signed row arrangements (the two low-row orders are redundant). -/
theorem chargedQPOneHighTripleSum_antisym {I : Type*} {q t : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (K : I→I→I→MvPolynomial (Fin t) ℂ) :
    (∑ k∈U,∑ j∈L,∑ i∈L,MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*
      (K i j k-K i k j-K j i k+K j k i+K k i j-K k j i))=
      2*chargedQPOneHighTripleSum L U T u K := by
  classical
  have hswap :
      (∑ k∈U,∑ j∈L,∑ i∈L,MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*
        (K j i k-K j k i+K k j i))= -chargedQPOneHighTripleSum L U T u K := by
    unfold chargedQPOneHighTripleSum
    simp only [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [chargedTensorAlt_to_head T hAlt j i (Fin.cons k u),map_neg]
    ring
  have he (i j k : I) :
      K i j k-K i k j-K j i k+K j k i+K k i j-K k j i =
        (K i j k-K i k j+K k i j)-(K j i k-K j k i+K k j i) := by ring
  simp only [he,mul_sub,Finset.sum_sub_distrib]
  rw [hswap]
  change chargedQPOneHighTripleSum L U T u K- -chargedQPOneHighTripleSum L U T u K=_
  ring

end FQHEResearch
