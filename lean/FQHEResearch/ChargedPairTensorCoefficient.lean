import FQHEResearch.ChargedExteriorContract
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace FQHEResearch
open scoped BigOperators

theorem chargedPairTensor_ordered_antisym {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedHeadAlt T)
    (K : I→I→ℂ) (u : Fin q→I) :
    (∑ j, ∑ i, (T (Fin.cons i (Fin.cons j u))*(K i j-K j i))) =
      2*(∑ j, ∑ i, (T (Fin.cons i (Fin.cons j u))*K i j)) := by
  classical
  have hswap : (∑ j, ∑ i, (T (Fin.cons i (Fin.cons j u))*K j i)) =
      -(∑ j, ∑ i, (T (Fin.cons i (Fin.cons j u))*K i j)) := by
    rw [Finset.sum_comm]
    simp only [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    rw [hAlt j i u]
    ring
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [hswap]
  ring

theorem chargedPairTensor_coefficient {I : Type*} [Fintype I] {q : ℕ}
    (T : (Fin (q+2)→I)→ℂ) (hAlt : chargedHeadAlt T)
    (κ : ℂ) (f g : I→ℂ) (u : Fin q→I) :
    (∑ j, ∑ i, (T (Fin.cons i (Fin.cons j u))*
      (4*κ*(f i*g j-f j*g i)))) =
      8*κ*chargedContract g (chargedContract f T) u := by
  classical
  have h := chargedPairTensor_ordered_antisym T hAlt (fun i j=>f i*g j) u
  calc
    _=4*κ*(∑ j, ∑ i,(T (Fin.cons i (Fin.cons j u))*(f i*g j-f j*g i))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _=4*κ*(2*(∑ j, ∑ i,(T (Fin.cons i (Fin.cons j u))*(f i*g j)))) := by rw [h]
    _=8*κ*chargedContract g (chargedContract f T) u := by
      have he : (∑ j, ∑ i,(T (Fin.cons i (Fin.cons j u))*(f i*g j))) =
          chargedContract g (chargedContract f T) u := by
        simp only [chargedContract, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [he]
      ring

end FQHEResearch
