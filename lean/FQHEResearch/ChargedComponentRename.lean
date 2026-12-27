import FQHEResearch.ChargedTransformPermutation
import FQHEResearch.ChargedMvEvalFaithful
import FQHEResearch.ChargedDeltaFactor
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedComponentMvPolynomial {a q : ℕ}
    (T : (Fin q→Fin 2 × Fin a)→ℂ) (ε : Fin q→Fin 2) :
    MvPolynomial (Fin q) ℂ :=
  ∑ r : Fin q→Fin 2 × Fin a,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i=> (r i).2.val))
      (if ∀ i, (r i).1=ε i then T r else 0)

theorem chargedComponentMvPolynomial_eval {a q : ℕ}
    (T : (Fin q→Fin 2 × Fin a)→ℂ) (ε : Fin q→Fin 2) (z : Fin q→ℂ) :
    MvPolynomial.eval z (chargedComponentMvPolynomial T ε) =
      chargedTensorTransform (fun i r=>chargedEvalCovector (ε i) (z i) r) q T id := by
  classical
  rw [chargedTensorTransform_explicit]
  simp only [chargedComponentMvPolynomial,map_sum,MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro r hr
  -- Finsupp product over all variables (including zeros, whose powers are 1).
  rw [Finsupp.prod_fintype]
  have he (i : Fin q) : (Finsupp.equivFunOnFinite.symm (fun j : Fin q=>(r j).2.val)) i =
      (r i).2.val := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j : Fin q=>(r j).2.val)) i
  simp only [he,id,chargedEvalCovector]
  by_cases h : ∀ i,(r i).1=ε i
  · simp [h,mul_comm]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : (∏ j : Fin q, (if (r j).1=ε j then z j^(r j).2.val else 0))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [if_neg h,hz]
    simp
  -- The g 0=1 premise of Finsupp.prod_fintype is simp, if not discharged.
  all_goals simp

theorem chargedTensorTransform_head_contract {I J : Type*} [Fintype J]
    (M : I→J→ℂ) (q : ℕ) (T : (Fin (q+1)→J)→ℂ)
    (u : Fin (q+1)→I) :
    chargedTensorTransform M (q+1) T u =
      chargedTensorTransform M q (chargedContract (M (u 0)) T) (Fin.tail u) := by
  change (∑ j, (M (u 0) j*chargedTensorTransform M q
    (fun v=>T (Fin.cons j v)) (Fin.tail u))) =
      chargedTensorTransform M q (fun v=>∑ j, (M (u 0) j*T (Fin.cons j v))) (Fin.tail u)
  rw [chargedTensorTransform_sum]

theorem chargedTensorTransform_swap_zero {I J : Type*} [Fintype J]
    (M : I→J→ℂ) (q : ℕ) (T : (Fin q→J)→ℂ) (hAlt : chargedTensorAlt T)
    (u : Fin q→I) (i j : Fin q)
    (hzero : chargedTensorTransform M q T (u ∘ Equiv.swap i j)=0) :
    chargedTensorTransform M q T u=0 := by
  by_cases h : i=j
  · subst j
    simpa using hzero
  · have he : (fun v=>T (v ∘ Equiv.swap i j)) = fun v=>-T v := by
      funext v
      exact hAlt v i j h
    rw [←chargedTensorTransform_perm,he,chargedTensorTransform_neg,neg_eq_zero] at hzero
    exact hzero

theorem chargedComponent_eval_coincidence_zero {a q : ℕ}
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (ε : Fin (q+2)→Fin 2) (z : Fin (q+2)→ℂ)
    (i j : Fin (q+2)) (hne : i≠j) (hz : z i=z j)
    (hPair : ∀ b c : Fin 2, ∀ u : Fin q→Fin 2 × Fin a,
      chargedPairDiagonalPolynomial T b c u=0) :
    MvPolynomial.eval z (chargedComponentMvPolynomial T ε)=0 := by
  classical
  let M : Fin (q+2)→(Fin 2 × Fin a)→ℂ :=
    fun i r=>chargedEvalCovector (ε i) (z i) r
  let σ : Equiv.Perm (Fin (q+2)) := Equiv.swap 0 i
  let k := σ.symm j
  let u : Fin (q+2)→Fin (q+2) := σ ∘ Equiv.swap 1 k
  have hσ : σ 0=i := by simp [σ]
  have hk : k≠0 := by
    intro h
    apply hne
    have hj : σ k=j := σ.apply_symm_apply j
    rw [h,hσ] at hj
    exact hj
  have h0 : u 0=i := by
    dsimp [u]
    rw [Equiv.swap_apply_of_ne_of_ne (by intro h; have h' := congrArg Fin.val h; change 0 = 1 at h'; omega : (0 : Fin (q+2))≠1) (Ne.symm hk),hσ]
  have h1 : u 1=j := by
    dsimp [u,k]
    simp
  have hPairZero (b c : Fin 2) (w : ℂ) :
    chargedContract (chargedEvalCovector b w)
      (chargedContract (chargedEvalCovector c w) T)=0 := by
    funext v
    rw [←chargedPairDiagonalPolynomial_eval]
    simp [hPair b c v]
  have hu : chargedTensorTransform M (q+2) T u=0 := by
    rw [chargedTensorTransform_head_contract,chargedTensorTransform_head_contract]
    have he0 : M (u 0)=chargedEvalCovector (ε i) (z i) := by rw [h0]
    have he1 : M (Fin.tail u 0)=chargedEvalCovector (ε j) (z i) := by
      change M (u 1)=_
      rw [h1,hz]
    rw [he0,he1,hPairZero,chargedTensorTransform_zero]
    rfl
  rw [chargedComponentMvPolynomial_eval]
  change chargedTensorTransform M (q+2) T id=0
  apply chargedTensorTransform_swap_zero M (q+2) T hAlt id 0 i
  apply chargedTensorTransform_swap_zero M (q+2) T hAlt (id ∘ Equiv.swap 0 i) 1 k
  exact hu

theorem chargedComponent_rename_coincidence_zero {a q : ℕ}
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (ε : Fin (q+2)→Fin 2)
    (hPair : ∀ b c : Fin 2, ∀ u : Fin q→Fin 2 × Fin a,
      chargedPairDiagonalPolynomial T b c u=0)
    (i j : Fin (q+2)) (hij : i<j) :
    MvPolynomial.rename (chargedCollapse i j) (chargedComponentMvPolynomial T ε)=0 := by
  apply chargedMv_eval_zero
  intro z
  rw [MvPolynomial.eval_rename]
  apply chargedComponent_eval_coincidence_zero T hAlt ε
    (z ∘ chargedCollapse i j) i j hij.ne _ hPair
  simp [Function.comp_def,chargedCollapse,hij.ne]

theorem chargedComponent_delta_divides {a q : ℕ}
    (T : (Fin (q+2)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (ε : Fin (q+2)→Fin 2)
    (hPair : ∀ b c : Fin 2, ∀ u : Fin q→Fin 2 × Fin a,
      chargedPairDiagonalPolynomial T b c u=0) :
    chargedVandermonde ∣ chargedComponentMvPolynomial T ε := by
  apply chargedVandermonde_dvd_of_coincidences
  exact chargedComponent_rename_coincidence_zero T hAlt ε hPair

end FQHEResearch
