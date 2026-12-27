import FQHEResearch.ChargedB02QPOneHighTripleSum

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedQPTrimerLowA (A B : ℂ[X]) (w : ℂ) : ℂ :=
  A.eval w+(9/11:ℂ)*B.derivative.eval w

/-- Exact scalar from contracting the two lower covectors and the
highest-C covector on the occupied rows. -/
noncomputable def chargedQPTrimerContraction {I : Type*} {q : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (u : Fin q→I)
    (A B C : I→ℂ[X]) (w : ℂ) : ℂ :=
  ∑ k∈U,∑ j∈L,∑ i∈L,T (Fin.cons i (Fin.cons j (Fin.cons k u)))*
    chargedQPTrimerLowA (A i) (B i) w*(B j).eval w*(C k).eval w

private theorem chargedQPTrimer_scalar_antisym {I : Type*} {q : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (A B C : I→ℂ[X]) (w : ℂ) :
    (∑ k∈U,∑ j∈L,∑ i∈L,T (Fin.cons i (Fin.cons j (Fin.cons k u)))*
      (132*((chargedQPTrimerLowA (A i) (B i) w*(B j).eval w-
        chargedQPTrimerLowA (A j) (B j) w*(B i).eval w)*(C k).eval w)))=
      264*chargedQPTrimerContraction L U T u A B C w := by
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
        (132*((chargedQPTrimerLowA (A i) (B i) w*(B j).eval w-
            chargedQPTrimerLowA (A j) (B j) w*(B i).eval w)*(C k).eval w)) =
      132*(T (Fin.cons i (Fin.cons j (Fin.cons k u)))*
        chargedQPTrimerLowA (A i) (B i) w*(B j).eval w*(C k).eval w -
        T (Fin.cons i (Fin.cons j (Fin.cons k u)))*
          chargedQPTrimerLowA (A j) (B j) w*(B i).eval w*(C k).eval w) := by ring
  simp only [hterm,←Finset.mul_sum,Finset.sum_sub_distrib]
  rw [hswap]
  change 132*(S- -S)=264*S
  ring

/-- Exact original 132 trimer contraction on the one-high part of
the physical projected tensor, with arbitrary polynomial spectator.
Higher-shell A/B terms and all spectator derivative terms cancel.
The only assumption is that lower-row highest coefficients C vanish,
which is a genuine algebraic characterization of the lower rows. -/
theorem chargedQPOneHighTrimer_physical {I : Type*} {q : ℕ}
    (L U : Finset I) (T : (Fin (q+3)→I)→ℂ) (hAlt : chargedTensorAlt T) (u : Fin q→I)
    (A B C : I→ℂ[X]) (hL : ∀ i∈L,C i=0)
    (w : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedQPOneHighTripleSum L U T u (fun i j k=>
      chargedTripleExtract q w
        (chargedSecondRowAt 0 (A i) (B i) (C i)
          (chargedSecondRowAt 1 (A j) (B j) (C j)
            (chargedSecondRowAt 2 (A k) (B k) (C k) ((chargedTripleLocalDelta q)^2*H)))))=
      MvPolynomial.C (132*chargedQPTrimerContraction L U T u A B C w)*
        chargedTripleSpecialize q w H := by
  classical
  let K : I→I→I→MvPolynomial (Fin q) ℂ := fun i j k=>
    chargedTripleExtract q w
      (chargedSecondRowAt 0 (A i) (B i) (C i)
        (chargedSecondRowAt 1 (A j) (B j) (C j)
          (chargedSecondRowAt 2 (A k) (B k) (C k) ((chargedTripleLocalDelta q)^2*H))))
  change chargedQPOneHighTripleSum L U T u K=_
  have hlocal (i j k : I) (hi : i∈L) (hj : j∈L) :
      K i j k-K i k j-K j i k+K j k i+K k i j-K k j i=
      MvPolynomial.C (132*
        (chargedQPTrimerLowA (A i) (B i) w*(B j).eval w-
         chargedQPTrimerLowA (A j) (B j) w*(B i).eval w)*(C k).eval w)*
        chargedTripleSpecialize q w H := by
    have hh := chargedTriplePhysical_reduction q w
      (Fin.cons (A i) (Fin.cons (A j) (Fin.cons (A k) Fin.elim0)))
      (Fin.cons (B i) (Fin.cons (B j) (Fin.cons (B k) Fin.elim0))) (C k) H
    unfold K chargedQPTrimerLowA
    simp only [hL i hi,hL j hj]
    simpa only [chargedTriplePhysicalAlternating,chargedQPTripleExtract_add,
      chargedQPTripleExtract_sub,Fin.cons_zero,Fin.cons_succ] using hh
  have he := chargedQPOneHighTripleSum_antisym L U T hAlt u K
  have hs :
      (∑ k∈U,∑ j∈L,∑ i∈L,MvPolynomial.C (T (Fin.cons i (Fin.cons j (Fin.cons k u))))*
        (K i j k-K i k j-K j i k+K j k i+K k i j-K k j i)) =
      MvPolynomial.C (264*chargedQPTrimerContraction L U T u A B C w)*
        chargedTripleSpecialize q w H := by
    rw [←chargedQPTrimer_scalar_antisym L U T hAlt u A B C w]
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

end FQHEResearch
