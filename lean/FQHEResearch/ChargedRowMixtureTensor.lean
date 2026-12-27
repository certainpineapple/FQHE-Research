import FQHEResearch.ChargedTransformPermutation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace FQHEResearch
open scoped BigOperators

def chargedOrderedLinear {I V : Type*} [AddCommMonoid V] [Module ℂ V] :
    (q : ℕ) → (Fin q→I→V→ₗ[ℂ]V) → (Fin q→I) → (V→ₗ[ℂ]V)
  | 0,_,_ => LinearMap.id
  | q+1,L,r => (L 0 (r 0)).comp
      (chargedOrderedLinear q (fun i=>L i.succ) (Fin.tail r))

noncomputable def chargedMixRows {I J V : Type*} [Fintype I]
    [AddCommMonoid V] [Module ℂ V] {q : ℕ}
    (M : I→J→ℂ) (L : Fin q→I→V→ₗ[ℂ]V) :
    Fin q→J→V→ₗ[ℂ]V :=
  fun i j=>∑ r, (M r j • L i r)

/-- Independently mixing every row and composing is the full product
of row coefficients, with every assignment retained. -/
theorem chargedOrderedLinear_mix {I J V : Type*} [Fintype I]
    [AddCommMonoid V] [Module ℂ V]
    (M : I→J→ℂ) (q : ℕ) (L : Fin q→I→V→ₗ[ℂ]V)
    (r : Fin q→J) (p : V) :
    chargedOrderedLinear q (chargedMixRows M L) r p =
      ∑ u : Fin q→I, ((∏ i : Fin q, M (u i) (r i)) • chargedOrderedLinear q L u p) := by
  classical
  induction q with
  | zero => simp [chargedOrderedLinear]
  | succ q ih =>
    change (∑ x : I, (M x (r 0) • L 0 x))
        (chargedOrderedLinear q (chargedMixRows M (fun i=>L i.succ)) (Fin.tail r) p) = _
    rw [ih (fun i=>L i.succ) (Fin.tail r)]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
      Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    let G : I × (Fin q→I)→V := fun x=>
      ((∏ i : Fin q,M (x.2 i) (Fin.tail r i))*M x.1 (r 0)) •
        L 0 x.1 (chargedOrderedLinear q (fun i=>L i.succ) x.2 p)
    change (∑ x : I,∑ u : Fin q→I,G (x,u))=_
    rw [← Fintype.sum_prod_type G]
    apply Fintype.sum_equiv (chargedConsEquiv I q)
    intro x
    let u : Fin (q+1)→I := chargedConsEquiv I q x
    have h0 : u 0=x.1 := by simp [u,chargedConsEquiv]
    have ht : Fin.tail u=x.2 := by simp [u,chargedConsEquiv]
    have hs (i : Fin q) : u i.succ=x.2 i := by
      exact congrFun ht i
    change G x = ((∏ i : Fin (q+1),M (u i) (r i)) •
      chargedOrderedLinear (q+1) L u p)
    rw [Fin.prod_univ_succ]
    simp [G,chargedOrderedLinear,h0,ht,hs,Fin.tail,mul_comm]

/-- Matrix multiplication in every coefficient index equals row-wise
mixing under the actual tensor projection sum. -/
theorem chargedTensorTransform_ordered_sum {I J V : Type*} [Fintype I] [Fintype J]
    [AddCommMonoid V] [Module ℂ V]
    (M : I→J→ℂ) (q : ℕ) (L : Fin q→I→V→ₗ[ℂ]V)
    (Q : (Fin q→J)→ℂ) (p : V) :
    (∑ u : Fin q→I, (chargedTensorTransform M q Q u • chargedOrderedLinear q L u p)) =
      ∑ v : Fin q→J, (Q v • chargedOrderedLinear q (chargedMixRows M L) v p) := by
  classical
  simp only [chargedTensorTransform_explicit,Finset.sum_smul,chargedOrderedLinear_mix,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  ring

end FQHEResearch
