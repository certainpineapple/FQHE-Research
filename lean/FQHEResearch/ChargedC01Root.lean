import FQHEResearch.ChargedC01Parameter
import FQHEResearch.JainA05RowProducts

/-! Polynomial division in one electron variable, and stability of
its evaluation kernel under every other electron's row. -/

open Function MvPolynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA05LocalRows JainA05RowSweep

variable {q : ℕ}

theorem remainder_at (i : Fin (q+1)) (t : ℂ) (f : P q) :
    ∃ g : P q, ∀ x, eval x f = (x i - t) * eval x g + eval (update x i t) f := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun x => by simp⟩
  | add a b ha hb =>
    obtain ⟨g,hg⟩ := ha
    obtain ⟨h,hh⟩ := hb
    exact ⟨g+h,fun x => by rw [map_add,map_add,map_add,hg x,hh x]; ring⟩
  | mul_X f j hf =>
    obtain ⟨g,hg⟩ := hf
    by_cases h : j = i
    · subst j
      refine ⟨f + C t * g,fun x => ?_⟩
      simp only [map_add,map_mul,eval_C,eval_X,update_self]
      rw [hg x]
      ring
    · refine ⟨g * X j,fun x => ?_⟩
      simp only [map_mul,eval_X,update_of_ne h]
      rw [hg x]
      ring

theorem root_dvd {i : Fin (q+1)} {t : ℂ} {f : P q}
    (h : ∀ x, x i = t → eval x f = 0) : X i - C t ∣ f := by
  obtain ⟨g,hg⟩ := remainder_at i t f
  refine ⟨g,sub_eq_zero.mp (chargedMv_eval_zero _ ?_)⟩
  intro x
  rw [map_sub,map_mul,map_sub,eval_X,eval_C,hg x,h _ (update_self _ _ _),add_zero,sub_self]

noncomputable def root (q : ℕ) (t : ℂ) : Submodule ℂ (P q) where
  carrier := {f | ∀ x : Fin (q+1) → ℂ, x 0 = t → eval x f = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro a b ha hb x hx
    rw [map_add,ha x hx,hb x hx,add_zero]
  smul_mem' := by
    intro c a ha x hx
    rw [Algebra.smul_def,map_mul,ha x hx,mul_zero]

theorem root_stable {t : ℂ} {f : P q} (hf : f ∈ root q t)
    (b : Fin (q+1)) (hb : b ≠ 0) (d : Row) : localRow d b f ∈ root q t := by
  obtain ⟨g,rfl⟩ := root_dvd (i:=0) (t:=t) (f:=f) hf
  have h : chargedPartial b (X 0 - C t) = 0 := by
    rw [chargedPartial_sub,chargedPartial_X,if_neg hb.symm,chargedPartial_C,sub_zero]
  intro x hx
  rw [localRow_apply,chargedRowAt_mul_independent _ _ _ _ _ h,map_mul,map_sub,eval_X,
    eval_C,hx,sub_self,zero_mul]

end FQHEResearch.ChargedC01
