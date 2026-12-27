import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedTensorTransform {I J : Type*} [Fintype J]
    (L : I→J→ℂ) : (q : ℕ) → ((Fin q→J)→ℂ) → ((Fin q→I)→ℂ)
  | 0,T => fun _ => T Fin.elim0
  | q+1,T => fun u => ∑ j, (L (u 0) j * chargedTensorTransform L q
      (fun v => T (Fin.cons j v)) (Fin.tail u))

def chargedTensorFixedSlices {I : Type*} [Fintype I]
    (L : I→I→ℂ) : (q : ℕ) → ((Fin q→I)→ℂ) → Prop
  | 0,_ => True
  | q+1,T => (∀ a u, ∑ j, (L a j*T (Fin.cons j u)) = T (Fin.cons a u)) ∧
    ∀ j, chargedTensorFixedSlices L q (fun v => T (Fin.cons j v))

theorem chargedTensorTransform_fixed {I : Type*} [Fintype I]
    (L : I→I→ℂ) (q : ℕ) (T : (Fin q→I)→ℂ)
    (h : chargedTensorFixedSlices L q T) :
    chargedTensorTransform L q T=T := by
  classical
  induction q with
  | zero =>
    funext u
    have he : Fin.elim0=u := by funext i; exact Fin.elim0 i
    simpa only [chargedTensorTransform,he]
  | succ q ih =>
    change (∀ a u, ∑ j, (L a j*T (Fin.cons j u)) = T (Fin.cons a u)) ∧
      ∀ j, chargedTensorFixedSlices L q (fun v => T (Fin.cons j v)) at h
    funext u
    simp only [chargedTensorTransform]
    have he : ∀ j : I, chargedTensorTransform L q (fun v=>T (Fin.cons j v)) =
        fun v=>T (Fin.cons j v) := fun j=>ih _ (h.2 j)
    simp only [he]
    rw [h.1, Fin.cons_self_tail]

/-- Actual finite linearity of every coordinate transform. -/
theorem chargedTensorTransform_sum {I J K : Type*} [Fintype J] [Fintype K]
    (L : I→J→ℂ) (q : ℕ) (c : K→ℂ) (T : K→(Fin q→J)→ℂ)
    (u : Fin q→I) :
    chargedTensorTransform L q (fun v=>∑ k, (c k*T k v)) u =
      ∑ k, (c k*chargedTensorTransform L q (T k) u) := by
  classical
  induction q with
  | zero => rfl
  | succ q ih =>
    simp only [chargedTensorTransform]
    have he (j : J) :
        chargedTensorTransform L q (fun v=>∑ k, (c k*T k (Fin.cons j v))) (Fin.tail u) =
        ∑ k, (c k*chargedTensorTransform L q (fun v=>T k (Fin.cons j v)) (Fin.tail u)) :=
      ih (fun k v=>T k (Fin.cons j v)) (Fin.tail u)
    simp only [he, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    ring

/-- Tensor action of a matrix product equals successive tensor actions. -/
theorem chargedTensorTransform_comp {I J K : Type*} [Fintype J] [Fintype K]
    (M : I→J→ℂ) (N : J→K→ℂ) (q : ℕ)
    (T : (Fin q→K)→ℂ) (u : Fin q→I) :
    chargedTensorTransform M q (chargedTensorTransform N q T) u =
      chargedTensorTransform (fun i k=>∑ j, (M i j*N j k)) q T u := by
  classical
  induction q with
  | zero => rfl
  | succ q ih =>
    change (∑ j : J, (M (u 0) j * chargedTensorTransform M q
      (fun v => chargedTensorTransform N (q+1) T (Fin.cons j v)) (Fin.tail u))) =
      ∑ k : K, ((∑ j : J, (M (u 0) j*N j k)) *
        chargedTensorTransform (fun i k => ∑ j, (M i j*N j k)) q
          (fun v => T (Fin.cons k v)) (Fin.tail u))
    have he (j : J) :
        chargedTensorTransform M q (fun v=>chargedTensorTransform N (q+1) T (Fin.cons j v))
          (Fin.tail u) =
        ∑ k, (N j k*chargedTensorTransform M q
          (chargedTensorTransform N q (fun v=>T (Fin.cons k v))) (Fin.tail u)) := by
      simp only [chargedTensorTransform, Fin.cons_zero, Fin.tail_cons]
      exact chargedTensorTransform_sum M q (N j)
        (fun k=>chargedTensorTransform N q (fun v=>T (Fin.cons k v))) (Fin.tail u)
    simp only [he, ih, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j hj
    ring

/-- If MN fixes every slice, applying N to all coordinates gives a
single reconstructing coefficient tensor, not unrelated slice quotients. -/
theorem chargedTensorTransform_reconstruct {I J : Type*} [Fintype I] [Fintype J]
    (M : I→J→ℂ) (N : J→I→ℂ) (q : ℕ) (T : (Fin q→I)→ℂ)
    (h : chargedTensorFixedSlices (fun i k=>∑ j, (M i j*N j k)) q T) :
    ∃ Q : (Fin q→J)→ℂ, chargedTensorTransform M q Q=T := by
  refine ⟨chargedTensorTransform N q T,?_⟩
  funext u
  rw [chargedTensorTransform_comp]
  exact congrFun (chargedTensorTransform_fixed _ q T h) u

end FQHEResearch
