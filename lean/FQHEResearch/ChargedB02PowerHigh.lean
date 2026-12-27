import FQHEResearch.ChargedB02PowerTrimerLocal

namespace FQHEResearch.PowerQP
open MvPolynomial

/-- Reuse the p = 2 covector algebra after adjusting its derivative weight.
The differential rows themselves still use the original A, B, C. -/
noncomputable def trimerA {I : Type*} (p : ℕ) (A B : I → Polynomial ℂ) (i : I) :
    Polynomial ℂ := A i + Polynomial.C ((beta p:ℂ)-9/11)*(B i).derivative

theorem trimerA_eval {I : Type*} (p : ℕ) (A B : I → Polynomial ℂ) (i : I) (w : ℂ) :
    chargedQPTrimerLowA (trimerA p A B i) (B i) w =
      (A i).eval w + (beta p:ℂ)*(B i).derivative.eval w := by
  simp only [chargedQPTrimerLowA,trimerA,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C]
  ring

private theorem scalarAlt (α : ℂ) {I : Type*} {q : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (A B C : I→Polynomial ℂ) (w : ℂ) :
    (∑ k∈U,∑ j∈L,∑ i∈L,T (Fin.cons i (Fin.cons j (Fin.cons k u)))*
      (α*((chargedQPTrimerLowA (A i) (B i) w*(B j).eval w-
        chargedQPTrimerLowA (A j) (B j) w*(B i).eval w)*(C k).eval w)))=
      (2*α)*chargedQPTrimerContraction L U T u A B C w := by
  classical
  let S := chargedQPTrimerContraction L U T u A B C w
  have hswap :
      (∑ k∈U,∑ j∈L,∑ i∈L,T (Fin.cons i (Fin.cons j (Fin.cons k u)))*
        chargedQPTrimerLowA (A j) (B j) w*(B i).eval w*(C k).eval w)= -S := by
    unfold S chargedQPTrimerContraction
    simp only [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [chargedTensorAlt_to_head T hAlt j i (Fin.cons k u)]
    ring
  have hterm (i j k : I) :
      T (Fin.cons i (Fin.cons j (Fin.cons k u)))*
        (α*((chargedQPTrimerLowA (A i) (B i) w*(B j).eval w-
            chargedQPTrimerLowA (A j) (B j) w*(B i).eval w)*(C k).eval w)) =
      α*(T (Fin.cons i (Fin.cons j (Fin.cons k u)))*
        chargedQPTrimerLowA (A i) (B i) w*(B j).eval w*(C k).eval w -
        T (Fin.cons i (Fin.cons j (Fin.cons k u)))*
          chargedQPTrimerLowA (A j) (B j) w*(B i).eval w*(C k).eval w) := by ring
  simp only [hterm,←Finset.mul_sum,Finset.sum_sub_distrib]
  rw [hswap]
  change α*(S- -S)=(2*α)*S
  ring

theorem oneHigh (p : ℕ) (hp : 1 ≤ p) {I : Type*} {q : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (A B C : I→Polynomial ℂ) (hL : ∀ i∈L,C i=0)
    (w : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedQPOneHighTripleSum L U T u (fun i j k=>
      trimerRead p q w
        (chargedSecondRowAt 0 (A i) (B i) (C i)
          (chargedSecondRowAt 1 (A j) (B j) (C j)
            (chargedSecondRowAt 2 (A k) (B k) (C k) ((chargedTripleLocalDelta q)^p*H)))))=
      MvPolynomial.C (alpha p*chargedQPTrimerContraction L U T u (trimerA p A B) B C w)*
        chargedTripleSpecialize q w H := by
  classical
  let K : I→I→I→MvPolynomial (Fin q) ℂ := fun i j k=>
    trimerRead p q w
      (chargedSecondRowAt 0 (A i) (B i) (C i)
        (chargedSecondRowAt 1 (A j) (B j) (C j)
          (chargedSecondRowAt 2 (A k) (B k) (C k) ((chargedTripleLocalDelta q)^p*H))))
  change chargedQPOneHighTripleSum L U T u K=_
  have hlocal (i j k : I) (hi : i∈L) (hj : j∈L) :
      K i j k-K i k j-K j i k+K j k i+K k i j-K k j i=
      MvPolynomial.C (alpha p*
        (chargedQPTrimerLowA (trimerA p A B i) (B i) w*(B j).eval w-
         chargedQPTrimerLowA (trimerA p A B j) (B j) w*(B i).eval w)*(C k).eval w)*
        chargedTripleSpecialize q w H := by
    unfold K
    simp only [hL i hi,hL j hj,trimerA_eval]
    exact trimer_local p hp q w (A i) (B i) (A j) (B j) (A k) (B k) (C k) H
  have he := chargedQPOneHighTripleSum_antisym L U T hAlt u K
  have hs :
      (∑ k∈U,∑ j∈L,∑ i∈L,MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*
        (K i j k-K i k j-K j i k+K j k i+K k i j-K k j i)) =
      MvPolynomial.C ((2*alpha p)*chargedQPTrimerContraction L U T u (trimerA p A B) B C w)*
        chargedTripleSpecialize q w H := by
    rw [←scalarAlt (alpha p) L U T hAlt u (trimerA p A B) B C w]
    simp only [map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [hlocal i j k hi hj]
    simp only [map_mul]
    ring
  rw [hs] at he
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ q
  apply mul_left_cancel₀ (show (2 : MvPolynomial (Fin q) ℂ)≠0 by
    have hn : (MvPolynomial.C (2:ℂ) : MvPolynomial (Fin q) ℂ)=2 := by simp only [map_ofNat]
    rw [←hn]
    exact MvPolynomial.C_ne_zero.mpr (by norm_num))
  rw [←he]
  simp only [map_mul,map_ofNat]
  ring

theorem noHigh (p : ℕ) (hp : 1 ≤ p) {I : Type*} {q : ℕ}
    (L : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (A B : I→Polynomial ℂ) (w : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedQPHeadTripleSum L T u (fun i j k=>
      trimerRead p q w
        (chargedSecondRowAt 0 (A i) (B i) 0
          (chargedSecondRowAt 1 (A j) (B j) 0
            (chargedSecondRowAt 2 (A k) (B k) 0 ((chargedTripleLocalDelta q)^p*H)))))=0 := by
  classical
  let K : I→I→I→MvPolynomial (Fin q) ℂ := fun i j k=>
    trimerRead p q w
      (chargedSecondRowAt 0 (A i) (B i) 0
        (chargedSecondRowAt 1 (A j) (B j) 0
          (chargedSecondRowAt 2 (A k) (B k) 0 ((chargedTripleLocalDelta q)^p*H))))
  change chargedQPHeadTripleSum L T u K=0
  have hz (i j k : I) :
      K i j k-K i k j-K j i k+K j k i+K k i j-K k j i=0 := by
    unfold K
    have hh := trimer_local p hp q w (A i) (B i) (A j) (B j) (A k) (B k) 0 H
    simpa only [ordered,Polynomial.eval_zero,mul_zero,map_zero,zero_mul] using hh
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

end FQHEResearch.PowerQP
