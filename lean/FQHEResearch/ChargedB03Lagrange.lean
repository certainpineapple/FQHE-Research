import FQHEResearch.ChargedB03Triple
import Mathlib.Algebra.Polynomial.Roots

/-! B.25. The missing highest power in the last singleton gives a
sum rule. Work over the domain of center polynomials, so that no
genericity or field-of-fractions hypotheses are needed. -/

namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainDifferenceParity JainA02CollapseDegree

variable {k : ℕ}

section
open Polynomial

theorem lagrange_sum (P : Polynomial (Centers k)) (hd : P.natDegree < k-1)
    (D : Fin k → Centers k) (he : ∀ i, P.eval (MvPolynomial.X i) = D i * weight i) :
    ∑ i, D i = 0 := by
  let x : Fin k → Centers k := MvPolynomial.X
  let F (i : Fin k) : Polynomial (Centers k) :=
    ∏ j ∈ Finset.univ.erase i, (X - C (x j))
  let Q := ∑ i, C (D i) * F i
  have hf (i) : (F i).natDegree = k-1 := by simp [F]
  have hq : Q.natDegree ≤ k-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (hf i).le
  have hx : Function.Injective x := by
    intro i j hij
    by_contra h
    exact (JainA02Eq15Product.generic_diff_prime j i (Ne.symm h)).ne_zero (sub_eq_zero.mpr hij)
  have heq : P = Q := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · intro i
      rw [eval_sub,sub_eq_zero]
      unfold Q
      rw [eval_finset_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · simp only [eval_mul,eval_C,F,eval_prod,eval_sub,eval_X]
        exact he i
      · intro j _ hji
        rw [eval_mul]
        apply mul_eq_zero_of_right
        unfold F
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ i⟩)
          (by simp)
    · rw [Fintype.card_fin]
      exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
  have hz := coeff_eq_zero_of_natDegree_lt hd
  rw [heq] at hz
  have hm (i) : (F i).coeff (k-1) = 1 := by
    rw [← hf i,coeff_natDegree]
    exact monic_prod_X_sub_C _ _
  simpa only [Q,finset_sum_coeff,coeff_C_mul,hm,mul_one] using hz

end

open MvPolynomial

def lastFree (i j : Fin k) : Fin k ⊕ Fin 3 → Fin (k+1) :=
  Sum.elim Fin.succ ![i.succ,j.succ,0]

theorem Balanced.sum (A : RPoly k 3) {γ : ℝ} (B : Balanced 1 γ A)
    {i j : Fin k} (hij : i ≠ j) : ∑ r, triple A i j r = 0 := by
  let P := finSuccEquiv ℂ k (rename (lastFree i j) A)
  have he : Finset.univ.filter (fun u => lastFree i j u = 0) = {Sum.inr 2} := by
    ext x
    cases x with
    | inl u => simp [lastFree]
    | inr u => fin_cases u <;> simp [lastFree]
  have hd : P.natDegree < k-1 := by
    unfold P
    rw [natDegree_finSuccEquiv]
    have hb := collapse_degree_bound (lastFree i j) A _ (fun l => le_refl (degreeOf l A)) 0
    rw [he,Finset.sum_singleton] at hb
    have := B.single 2
    omega
  apply mul_left_cancel₀ (mul_ne_zero (weight_ne i) (weight_ne j))
  rw [mul_zero,Finset.mul_sum]
  apply lagrange_sum P hd
  intro r
  have hr : dropZero r ∘ lastFree i j = Sum.elim id (tri i j r) := by
    funext x
    cases x with
    | inl u => rfl
    | inr u => fin_cases u <;> rfl
  unfold P
  rw [eval_split_zero,rename_rename,hr,← place,B.factor (tri_valid hij r)]
  rw [denom,Fin.prod_univ_three]
  change weight i * weight j * weight r * triple A i j r = _
  ring

end FQHEResearch.SingleHole
