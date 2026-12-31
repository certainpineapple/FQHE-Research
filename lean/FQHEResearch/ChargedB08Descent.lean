import FQHEResearch.ChargedB05Rotation
import FQHEResearch.ChargedB05Raise

/-! A single special row at infinity. The physical lowering operator
preserves the ordinary rows and shifts either exceptional monomial
one step. No angular decomposition or energy hypothesis is needed. -/

namespace FQHEResearch.Promotion
open Exciton JainA05LocalRows
open SingleQP hiding Row
open Polynomial Function

variable {p m q j : ℕ}

theorem down_a (P m j : ℕ) :
    rotateLow .down P m (a (m+j)) = -((j:ℂ)+1) • a (m+(j+1)) := by
  apply Prod.ext <;>
    simp only [rotateLow,rotate,lift,a,e,orbit,derivative_X_pow,Nat.succ_sub_one,
      Prod.smul_fst,Prod.smul_snd,Polynomial.smul_eq_C_mul,map_zero,mul_zero,sub_zero]
    <;> simp only [pow_succ,Nat.cast_add,Nat.cast_one,map_add,map_neg,map_natCast,map_one] <;> ring

theorem down_b (P m j : ℕ) :
    rotateLow .down P m (b P (m+j)) = -((j:ℂ)+1) • b P (m+(j+1)) := by
  apply Prod.ext <;>
    simp only [rotateLow,rotate,lift,b,orbit,derivative_C_mul,derivative_X_pow,
      Nat.succ_sub_one,map_neg,Prod.smul_fst,Prod.smul_snd,Polynomial.smul_eq_C_mul,
      mul_zero,sub_zero] <;>
    simp only [pow_succ,Nat.cast_add,Nat.cast_one,map_add,map_natCast,map_ofNat,map_one] <;> ring

noncomputable abbrev descend (p m q : ℕ) : Poly q →ₗ[ℂ] Poly q :=
  electron .down (p*q+m)

theorem down_head (p m : ℕ) (r : Row) (T : Fin q → Row) :
    descend p m q (localDet p (head r T)) =
      localDet p (head (rotateLow .down (p*q) m r) T) +
        ∑ i,localDet p (head r (update T i (rotateLow .down (p*q) m (T i)))) := by
  rw [descend,electron_det,Fin.sum_univ_succ]
  simp only [head_zero,head_succ,update_head,update_tail]

theorem head_smul (p : ℕ) (r : Row) (T : Fin q → Row) (c : ℂ) :
    localDet p (head (c • r) T) = c • localDet p (head r T) := by
  simpa only [update_head] using localDet_smul p (head r T) 0 c r

def Subleading (P m j : ℕ) (r : Row) : Prop :=
  ∃ t : ℕ, (t ≤ j ∧ r = a (m+t)) ∨ (t < j ∧ r = b P (m+t))

noncomputable def rest (p m q j : ℕ) : Submodule ℂ (Poly q) :=
  Submodule.span ℂ {f | ∃ (r : Row) (T : Fin q → Row), Subleading (p*q) m j r ∧
    (∀ i, T i ∈ Shell p m q) ∧ f = localDet p (head r T)}

theorem rest_mem {r : Row} (hr : Subleading (p*q) m j r)
    {T : Fin q → Row} (hT : ∀ i, T i ∈ Shell p m q) :
    localDet p (head r T) ∈ rest p m q j :=
  Submodule.subset_span ⟨r,T,hr,hT,rfl⟩

theorem rest_mono {k : ℕ} (h : j ≤ k) : rest p m q j ≤ rest p m q k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,T,⟨t,ht⟩,hT,rfl⟩
  exact rest_mem ⟨t,ht.imp (fun e => ⟨e.1.trans h,e.2⟩) (fun e => ⟨e.1.trans_le h,e.2⟩)⟩ hT

theorem down_rest (hP : 1 ≤ p*q) :
    rest p m q j ≤ (rest p m q (j+1)).comap (descend p m q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r,T,hr,hT,rfl⟩
  change descend p m q (localDet p (head r T)) ∈ rest p m q (j+1)
  rw [down_head]
  apply Submodule.add_mem
  · obtain ⟨t,⟨ht,rfl⟩|⟨ht,rfl⟩⟩ := hr
    · rw [down_a,head_smul]
      exact Submodule.smul_mem _ _ (rest_mem ⟨t+1,Or.inl ⟨by omega,rfl⟩⟩ hT)
    · rw [down_b,head_smul]
      exact Submodule.smul_mem _ _ (rest_mem ⟨t+1,Or.inr ⟨by omega,rfl⟩⟩ hT)
  · apply Submodule.sum_mem
    intro i _
    exact rest_mono (Nat.le_succ _) (rest_mem hr (update_low i hT
      (rotateLow_shell .down hP _ (hT i))))

end FQHEResearch.Promotion
