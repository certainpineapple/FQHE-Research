import FQHEResearch.ChargedCenterDivision
import FQHEResearch.ChargedAllSlotAlternation
import Mathlib.Algebra.Polynomial.BigOperators

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedEvalCovector {a : ℕ} (b : Fin 2) (w : ℂ) :
    (Fin 2 × Fin a)→ℂ :=
  fun i => if i.1=b then w^i.2.val else 0

noncomputable def chargedSlotPolynomial {a q : ℕ}
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) (b : Fin 2)
    (u : Fin q→Fin 2 × Fin a) : ℂ[X] :=
  ∑ i : Fin 2 × Fin a,
    (C (if i.1=b then T (Fin.cons i u) else 0) * X^i.2.val)

theorem chargedSlotPolynomial_eval {a q : ℕ}
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) (b : Fin 2)
    (u : Fin q→Fin 2 × Fin a) (w : ℂ) :
    (chargedSlotPolynomial T b u).eval w =
      chargedContract (chargedEvalCovector b w) T u := by
  classical
  simp only [chargedSlotPolynomial, chargedContract, chargedEvalCovector,
    eval_finset_sum, eval_mul, eval_pow, eval_X, eval_C]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases he : i.1=b <;> simp [he,mul_comm]

theorem chargedSlotPolynomial_natDegree {a q : ℕ} (ha : 0<a)
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) (b : Fin 2)
    (u : Fin q→Fin 2 × Fin a) :
    (chargedSlotPolynomial T b u).natDegree<a := by
  unfold chargedSlotPolynomial
  have h : (∑ i : Fin 2 × Fin a,
      (C (if i.1=b then T (Fin.cons i u) else 0) * X^i.2.val)).natDegree ≤ a-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    calc
      (C (if i.1=b then T (Fin.cons i u) else 0) * X^i.2.val).natDegree ≤
          (X^i.2.val : ℂ[X]).natDegree := natDegree_C_mul_le _ _
      _ = i.2.val := natDegree_X_pow _
      _ ≤ a-1 := by have hi' := i.2.isLt; omega
  omega

/-- The chosen variable k is moved to head by a transposition. -/
def chargedSlotSwap {a q : ℕ} (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ)
    (k : Fin (q+1)) : (Fin (q+1)→Fin 2 × Fin a)→ℂ :=
  fun u => T (u ∘ Equiv.swap 0 k)

theorem chargedSlotSwap_eval_zero {a q : ℕ}
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (S : Finset ℂ)
    (hKer : ∀ w∈S,∀ b : Fin 2, chargedContract (chargedEvalCovector b w) T=0)
    (k : Fin (q+1)) (b : Fin 2) (u : Fin q→Fin 2 × Fin a)
    (w : ℂ) (hw : w∈S) :
    (chargedSlotPolynomial (chargedSlotSwap T k) b u).eval w=0 := by
  classical
  rw [chargedSlotPolynomial_eval]
  have h := congrFun (hKer w hw b) u
  by_cases hk : k=0
  · subst k
    simpa [chargedSlotSwap, chargedContract] using h
  · have hswap : chargedSlotSwap T k = fun v => -T v := by
      funext v
      exact hAlt v 0 k (Ne.symm hk)
    rw [hswap]
    simp only [chargedContract,mul_neg,Finset.sum_neg_distrib]
    have hh : (∑ i : Fin 2 × Fin a, (chargedEvalCovector b w i*T (Fin.cons i u)))=0 := h
    rw [hh,neg_zero]

/-- Original L181: every chosen component in every variable is divisible
by the actual product of contracted pair centers. No W-root or degree
condition is separately assumed. -/
theorem chargedTensor_all_slots_divide {a q : ℕ}
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (S : Finset ℂ)
    (ha : S.card<a)
    (hKer : ∀ w∈S,∀ b : Fin 2, chargedContract (chargedEvalCovector b w) T=0) :
    ∀ (k : Fin (q+1)) (b : Fin 2) (u : Fin q→Fin 2 × Fin a),
      ∃ Q : ℂ[X],
        chargedSlotPolynomial (chargedSlotSwap T k) b u=chargedCenterProduct S*Q ∧
        Q.natDegree<a-S.card := by
  intro k b u
  apply chargedCenterProduct_division_bound S _ a
    (fun w hw=>chargedSlotSwap_eval_zero T hAlt S hKer k b u w hw)
    (chargedSlotPolynomial_natDegree (by omega) _ b u) ha

end FQHEResearch
