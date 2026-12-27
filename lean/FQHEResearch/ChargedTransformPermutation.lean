import FQHEResearch.ChargedContractTransform
import FQHEResearch.ChargedAllSlotAlternation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

namespace FQHEResearch
open scoped BigOperators

def chargedConsEquiv (J : Type*) (q : ℕ) :
    J × (Fin q→J) ≃ (Fin (q+1)→J) where
  toFun x := Fin.cons x.1 x.2
  invFun u := (u 0,Fin.tail u)
  left_inv x := by cases x; simp
  right_inv u := by simp [Fin.cons_self_tail]

theorem chargedTensorTransform_explicit {I J : Type*} [Fintype J]
    (M : I→J→ℂ) (q : ℕ) (T : (Fin q→J)→ℂ) (u : Fin q→I) :
    chargedTensorTransform M q T u =
      ∑ v : Fin q→J, ((∏ i : Fin q, M (u i) (v i))*T v) := by
  classical
  induction q with
  | zero =>
    have h (v : Fin 0→J) : v=Fin.elim0 := by funext i; exact Fin.elim0 i
    simp [chargedTensorTransform,h]
  | succ q ih =>
    simp only [chargedTensorTransform,ih,Finset.mul_sum]
    let G : J × (Fin q→J)→ℂ := fun x=>M (u 0) x.1 *
      ((∏ i : Fin q, M (Fin.tail u i) (x.2 i))*T (Fin.cons x.1 x.2))
    change (∑ x : J, ∑ v : Fin q→J, G (x,v)) = _
    rw [← Fintype.sum_prod_type G]
    apply Fintype.sum_equiv (chargedConsEquiv J q)
    intro x
    let v : Fin (q+1)→J := chargedConsEquiv J q x
    change M (u 0) x.1 * ((∏ i : Fin q, M (Fin.tail u i) (x.2 i))*T v) =
      (∏ i : Fin (q+1), M (u i) (v i))*T v
    have h0 : v 0=x.1 := by simp [v,chargedConsEquiv]
    have hs (i : Fin q) : v i.succ=x.2 i := by simp [v,chargedConsEquiv]
    rw [Fin.prod_univ_succ,h0]
    simp only [hs,Fin.tail]
    ring

def chargedTuplePerm {J : Type*} {q : ℕ} (π : Equiv.Perm (Fin q)) :
    (Fin q→J) ≃ (Fin q→J) where
  toFun v := v ∘ π
  invFun v := v ∘ π.symm
  left_inv v := by funext i; simp [Function.comp_def]
  right_inv v := by funext i; simp [Function.comp_def]

theorem chargedTensorTransform_perm {I J : Type*} [Fintype J]
    (M : I→J→ℂ) (q : ℕ) (T : (Fin q→J)→ℂ) (π : Equiv.Perm (Fin q))
    (u : Fin q→I) :
    chargedTensorTransform M q (fun v=>T (v ∘ π)) u =
      chargedTensorTransform M q T (u ∘ π) := by
  classical
  rw [chargedTensorTransform_explicit,chargedTensorTransform_explicit]
  apply Fintype.sum_equiv (chargedTuplePerm π)
  intro v
  change (∏ i, M (u i) (v i))*T (v ∘ π) =
    (∏ i, M (u (π i)) (v (π i)))*T (v ∘ π)
  congr 1
  symm
  exact Fintype.prod_equiv π _ _ (fun i=>rfl)

theorem chargedTensorTransform_neg {I J : Type*} [Fintype J]
    (M : I→J→ℂ) (q : ℕ) (T : (Fin q→J)→ℂ) (u : Fin q→I) :
    chargedTensorTransform M q (fun v=>-T v) u =
      -chargedTensorTransform M q T u := by
  classical
  rw [chargedTensorTransform_explicit,chargedTensorTransform_explicit]
  simp only [mul_neg,Finset.sum_neg_distrib]

theorem chargedTensorTransform_alt_inverse {I J : Type*} [Fintype J]
    (M : I→J→ℂ) (hM : Function.Injective (chargedMatrixApply M))
    (q : ℕ) (Q : (Fin q→J)→ℂ)
    (hAlt : chargedTensorAlt (chargedTensorTransform M q Q)) :
    chargedTensorAlt Q := by
  intro v i j hne
  have he : chargedTensorTransform M q (fun u=>Q (u ∘ Equiv.swap i j)) =
      chargedTensorTransform M q (fun u=>-Q u) := by
    funext u
    rw [chargedTensorTransform_perm,chargedTensorTransform_neg]
    exact hAlt u i j hne
  exact congrFun (chargedTensorTransform_injective M hM q he) v

end FQHEResearch
