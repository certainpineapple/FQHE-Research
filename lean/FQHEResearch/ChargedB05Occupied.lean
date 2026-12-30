import FQHEResearch.ChargedB05Chains
import FQHEResearch.ChargedB05Shear

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function Polynomial

variable {p m q u v D : ℕ}

/-- At each position, keep the row or add a multiple of a common,
unchanged, occupied lowest-level orbital. -/
def Shears (R T : Fin (q+1) → Row) (i : Fin (q+1)) : Prop :=
  R i = T i ∨ ∃ (j : Fin (q+1)) (s : ℕ) (c : ℂ),
    j≠i ∧ R j=e s ∧ T j=e s ∧ R i=T i+c • e s

private theorem coherent_shears_aux (p m : ℕ) (R T : Fin (q+1) → Row)
    (h : ∀ i, Shears R T i) (S : Finset (Fin (q+1))) :
    coherent p m (fun i=>if i∈S then R i else T i) = coherent p m T := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let W := fun j=>if j∈S then R j else T j
    have he : (fun j=>if j∈insert i S then R j else T j) = update W i (R i) := by
      funext j
      by_cases hj : j=i
      · subst j
        simp
      · simp [W,hj]
    have ht : update W i (T i) = W := by
      have hf : W i = T i := if_neg hi
      rw [←hf,update_eq_self]
    rw [he]
    rcases h i with hh | ⟨j,s,c,hj,hr,ht',hh⟩
    · rw [hh,ht]
      exact ih
    · have hw : W j=e s := by simp [W,hr,ht']
      rw [hh,coherent_shear p m s W hj hw,ht]
      exact ih

theorem coherent_shears (p m : ℕ) (R T : Fin (q+1) → Row)
    (h : ∀ i, Shears R T i) : coherent p m R = coherent p m T := by
  simpa using coherent_shears_aux p m R T h Finset.univ

theorem second_change (c d : ℂ) (s : ℕ) :
    second c (s+1) = second d (s+1) + ((d-c)*((s+1:ℕ):ℂ)) • e s := by
  apply Prod.ext <;>
    simp only [second,e,derivative_X_pow,Nat.succ_sub_one,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_C_mul,map_mul,map_sub,mul_zero,add_zero]
  ring

noncomputable def input (m : ℕ) (c : ℂ) (σ : Fin q ≃ Fin u ⊕ Fin v) :=
  head (e m) (chain c ∘ σ)

theorem input_first (m : ℕ) (c : ℂ) (σ : Fin q ≃ Fin u ⊕ Fin v) (i : Fin u) :
    input m c σ (σ.symm (.inl i)).succ = e i.val := by
  simp [input,chain]

theorem input_second (m : ℕ) (c : ℂ) (σ : Fin q ≃ Fin u ⊕ Fin v) (j : Fin v) :
    input m c σ (σ.symm (.inr j)).succ = second c j.val := by
  simp [input,chain]

/-- First branch. All first-level rows are occupied. -/
theorem coherent_A (p m : ℕ) (σ : Fin q ≃ Fin m ⊕ Fin v) (hv : v ≤ m+2)
    (c d : ℂ) : coherent p m (input m c σ) = coherent p m (input m d σ) := by
  apply coherent_shears
  intro i
  cases i using Fin.cases with
  | zero => exact Or.inl rfl
  | succ i =>
    obtain ⟨t,rfl⟩ := σ.symm.surjective i
    cases t with
    | inl i => exact Or.inl (by rw [input_first,input_first])
    | inr j =>
      obtain ⟨_|s,hs⟩ := j
      · exact Or.inl (by rw [input_second,input_second]; simp [second])
      by_cases h : s<m
      · let i : Fin m := ⟨s,h⟩
        refine Or.inr ⟨(σ.symm (.inl i)).succ,s,(d-c)*((s+1:ℕ):ℂ),by simp,
          input_first _ _ _ _,input_first _ _ _ _,?_⟩
        rw [input_second,input_second]
        exact second_change _ _ _
      · have he : s=m := by omega
        subst s
        refine Or.inr ⟨0,m,(d-c)*((m+1:ℕ):ℂ),(Fin.succ_ne_zero _).symm,rfl,rfl,?_⟩
        rw [input_second,input_second]
        exact second_change _ _ _

end FQHEResearch.Exciton
