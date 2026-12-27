import FQHEResearch.ChargedB02QPOrderedSecondRows
import FQHEResearch.FiniteMvPolynomialDomain

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedQPHeadTripleSum {I : Type*} {q t : ℕ}
    (L : Finset I) (T : (Fin (q+3)→I)→ℂ) (u : Fin q→I)
    (K : I→I→I→MvPolynomial (Fin t) ℂ) : MvPolynomial (Fin t) ℂ :=
  ∑ k∈L,∑ j∈L,∑ i∈L,MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*K i j k

private theorem chargedQPHeadTripleSum_swap01 {I : Type*} {q t : ℕ}
    (L : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (K : I→I→I→MvPolynomial (Fin t) ℂ) :
    chargedQPHeadTripleSum L T u (fun i j k=>K j i k)=
      -chargedQPHeadTripleSum L T u K := by
  classical
  unfold chargedQPHeadTripleSum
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

private theorem chargedQPHeadTripleSum_swap12 {I : Type*} {q t : ℕ}
    (L : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (K : I→I→I→MvPolynomial (Fin t) ℂ) :
    chargedQPHeadTripleSum L T u (fun i j k=>K i k j)=
      -chargedQPHeadTripleSum L T u K := by
  classical
  unfold chargedQPHeadTripleSum
  rw [Finset.sum_comm]
  simp only [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have h := chargedTensorAlt_to_head (fun v=>T (Fin.cons i v))
    (chargedTensorAlt_slice T hAlt i) k j u
  change T (Fin.cons i (Fin.cons k (Fin.cons j u))) =
      -T (Fin.cons i (Fin.cons j (Fin.cons k u))) at h
  rw [h,map_neg]
  ring

private theorem chargedQPHeadTripleSum_add {I : Type*} {q t : ℕ}
    (L : Finset I) (T : (Fin (q+3)→I)→ℂ) (u : Fin q→I)
    (K V : I→I→I→MvPolynomial (Fin t) ℂ) :
    chargedQPHeadTripleSum L T u (fun i j k=>K i j k+V i j k)=
      chargedQPHeadTripleSum L T u K+chargedQPHeadTripleSum L T u V := by
  simp only [chargedQPHeadTripleSum,mul_add,Finset.sum_add_distrib]

private theorem chargedQPHeadTripleSum_sub {I : Type*} {q t : ℕ}
    (L : Finset I) (T : (Fin (q+3)→I)→ℂ) (u : Fin q→I)
    (K V : I→I→I→MvPolynomial (Fin t) ℂ) :
    chargedQPHeadTripleSum L T u (fun i j k=>K i j k-V i j k)=
      chargedQPHeadTripleSum L T u K-chargedQPHeadTripleSum L T u V := by
  simp only [chargedQPHeadTripleSum,mul_sub,Finset.sum_sub_distrib]

/-- For a fixed spectator suffix and a chosen set L of admissible
head rows, six-term group alternation is exactly six times the
physical tensor sum, not an assumption on each ordered term. -/
theorem chargedQPHeadTripleSum_antisym {I : Type*} {q t : ℕ}
    (L : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (K : I→I→I→MvPolynomial (Fin t) ℂ) :
    chargedQPHeadTripleSum L T u (fun i j k=>
      K i j k-K i k j-K j i k+K j k i+K k i j-K k j i)=
      6*chargedQPHeadTripleSum L T u K := by
  have h01 := chargedQPHeadTripleSum_swap01 L T hAlt u K
  have h12 := chargedQPHeadTripleSum_swap12 L T hAlt u K
  have h120 := chargedQPHeadTripleSum_swap01 L T hAlt u (fun i j k=>K i k j)
  have h201 := chargedQPHeadTripleSum_swap12 L T hAlt u (fun i j k=>K j i k)
  have h210 := chargedQPHeadTripleSum_swap01 L T hAlt u (fun i j k=>K k i j)
  simp only [chargedQPHeadTripleSum_add,chargedQPHeadTripleSum_sub]
  rw [h210,h201,h120,h12,h01]
  ring

theorem chargedQPTripleExtract_add (q : ℕ) (w : ℂ)
    (H K : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleExtract q w (H+K)=chargedTripleExtract q w H+chargedTripleExtract q w K := by
  simp only [chargedTripleExtract_eq_jet,chargedTripleJet_add,mul_add]

theorem chargedQPTripleExtract_sub (q : ℕ) (w : ℂ)
    (H K : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleExtract q w (H-K)=chargedTripleExtract q w H-chargedTripleExtract q w K := by
  simp only [chargedTripleExtract_eq_jet,chargedTripleJet_sub,mul_sub]

/-- The exact actual no-high trimer contribution vanishes at the
tensor-sum level, for every finite set of low rows and arbitrary
outside spectator polynomial. -/
theorem chargedQPHeadTripleSum_noHigh {I : Type*} {q : ℕ}
    (L : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (A B : I→Polynomial ℂ) (w : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedQPHeadTripleSum L T u (fun i j k=>
      chargedTripleExtract q w
        (chargedSecondRowAt 0 (A i) (B i) 0
          (chargedSecondRowAt 1 (A j) (B j) 0
            (chargedSecondRowAt 2 (A k) (B k) 0 ((chargedTripleLocalDelta q)^2*H)))))=0 := by
  classical
  let K : I→I→I→MvPolynomial (Fin q) ℂ := fun i j k=>
    chargedTripleExtract q w
      (chargedSecondRowAt 0 (A i) (B i) 0
        (chargedSecondRowAt 1 (A j) (B j) 0
          (chargedSecondRowAt 2 (A k) (B k) 0 ((chargedTripleLocalDelta q)^2*H))))
  change chargedQPHeadTripleSum L T u K=0
  have hz (i j k : I) :
      K i j k-K i k j-K j i k+K j k i+K k i j-K k j i=0 := by
    have hh := chargedQPTriple_noHigh q w
      (Fin.cons (A i) (Fin.cons (A j) (Fin.cons (A k) Fin.elim0)))
      (Fin.cons (B i) (Fin.cons (B j) (Fin.cons (B k) Fin.elim0))) H
    unfold K
    simpa only [chargedTriplePhysicalAlternating,chargedQPTripleExtract_add,
      chargedQPTripleExtract_sub,Fin.cons_zero,Fin.cons_succ] using hh
  have he := chargedQPHeadTripleSum_antisym L T hAlt u K
  have h0 : chargedQPHeadTripleSum L T u (fun i j k=>
      K i j k-K i k j-K j i k+K j k i+K k i j-K k j i)=0 := by
    simp only [chargedQPHeadTripleSum,hz,mul_zero,Finset.sum_const_zero]
  rw [h0] at he
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ q
  exact (mul_eq_zero.mp he.symm).resolve_left (by
    have h6 : (MvPolynomial.C (6:ℂ) : MvPolynomial (Fin q) ℂ)=6 := by simp only [map_ofNat]
    rw [←h6]
    exact MvPolynomial.C_ne_zero.mpr (by norm_num))

end FQHEResearch
