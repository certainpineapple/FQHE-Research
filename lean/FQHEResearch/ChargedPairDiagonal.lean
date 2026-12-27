import FQHEResearch.ChargedTensorSliceDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedPairDiagonalPolynomial {a q : ℕ}
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (b c : Fin 2)
    (u : Fin q→Fin 2 × Fin a) : ℂ[X] :=
  ∑ r : Fin 2 × Fin a, ∑ t : Fin 2 × Fin a,
    (C (if r.1=b ∧ t.1=c then T (Fin.cons t (Fin.cons r u)) else 0) *
      X^(r.2.val+t.2.val))

theorem chargedPairDiagonalPolynomial_eval {a q : ℕ}
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (b c : Fin 2)
    (u : Fin q→Fin 2 × Fin a) (w : ℂ) :
    (chargedPairDiagonalPolynomial T b c u).eval w =
      chargedContract (chargedEvalCovector b w)
        (chargedContract (chargedEvalCovector c w) T) u := by
  classical
  simp only [chargedPairDiagonalPolynomial,chargedContract,chargedEvalCovector,
    eval_finset_sum,eval_mul,eval_pow,eval_X,eval_C,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hb : r.1=b <;> by_cases hc : t.1=c <;> simp [hb,hc,pow_add]
  <;> ring

theorem chargedPolynomial_zero_off_finite (p : ℂ[X]) (S : Finset ℂ)
    (h : ∀ w∉S,p.eval w=0) : p=0 := by
  classical
  letI : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k : ℂ)) (by intro a b h; change (a : ℂ)=(b : ℂ) at h; exact_mod_cast h)
  by_contra hp
  obtain ⟨w,hw⟩ := (S∪p.roots.toFinset).finite_toSet.exists_not_mem
  have hwS : w∉S := fun hmem=>hw (Finset.mem_union_left _ hmem)
  have hroot : w∈p.roots.toFinset := Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hp).mpr (h w hwS))
  exact hw (Finset.mem_union_right _ hroot)

theorem chargedPairDiagonalPolynomial_zero {a q : ℕ}
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (S : Finset ℂ)
    (hNext : ∀ w∉S,
      chargedContract (chargedEvalCovector (1 : Fin 2) w)
        (chargedContract (chargedEvalCovector (0 : Fin 2) w) T)=0)
    (b c : Fin 2) (u : Fin q→Fin 2 × Fin a) :
    chargedPairDiagonalPolynomial T b c u=0 := by
  apply chargedPolynomial_zero_off_finite _ S
  intro w hw
  rw [chargedPairDiagonalPolynomial_eval]
  have ha := chargedTensorAlt_to_head T hAlt
  have hbc : b=0 ∨ b=1 := by omega
  have hcc : c=0 ∨ c=1 := by omega
  rcases hbc with rfl|rfl <;> rcases hcc with rfl|rfl
  · rw [chargedContract_repeat_zero T ha]
    rfl
  · rw [chargedContract_anticommute T ha,hNext w hw]
    simp
  · rw [hNext w hw]
    rfl
  · rw [chargedContract_repeat_zero T ha]
    rfl

end FQHEResearch
