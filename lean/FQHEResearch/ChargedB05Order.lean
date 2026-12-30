import FQHEResearch.ChargedB05Special
import Mathlib.GroupTheory.Perm.Fin

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows Function Equiv Equiv.Perm
open SingleQP hiding Row

variable {p m q u v : ℕ}

private theorem perm_alt (D : Fin (q+1) → SingleQP.Row) (H : Poly q)
    (σ : Perm (Fin (q+1))) :
    alt (D ∘ σ) H = ((sign σ : ℤ):ℂ) • alt D H := by
  rw [alt,alt,Finset.smul_sum]
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Equiv.coe_mulLeft,map_mul,Units.val_mul,Int.cast_mul,smul_smul,← mul_assoc,
    ← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one,one_mul]
  rfl

theorem coherent_perm (p m : ℕ) (R : Fin (q+1) → Row) (σ : Perm (Fin (q+1))) :
    coherent p m (R ∘ σ) = ((sign σ : ℤ):ℂ) • coherent p m R := by
  rw [coherent,coherent,Finset.smul_sum]
  apply Fintype.sum_equiv σ
  intro i
  change alt _ _ = _ • alt (promoted p m R (σ i)) _
  rw [←perm_alt,promoted,update_comp_perm,σ.symm_apply_apply]
  rfl

theorem coherent_cycle (p m : ℕ) (R : Fin (q+1) → Row) (i : Fin (q+1)) :
    coherent p m (R ∘ i.cycleRange) = (-1:ℂ)^i.val • coherent p m R := by
  rw [coherent_perm,Fin.sign_cycleRange]
  simp

noncomputable def slots (h : q = u+v) : Fin q ≃ Fin u ⊕ Fin v :=
  (finCongr h).trans finSumFinEquiv.symm

theorem slots_left (h : q = u+v) (i : Fin u) :
    ((slots h).symm (.inl i)).val = i.val := by simp [slots]

theorem slots_right (h : q = u+v) (j : Fin v) :
    ((slots h).symm (.inr j)).val = u+j.val := by simp [slots]

/-- The head e_m follows the initial u lowest orbitals in level order. -/
noncomputable def blockRows (q m u : ℕ) (c : ℂ) (i : Fin (q+1)) : Row :=
  if i.val < u then e i.val else if i.val = u then e m else second c (i.val-u-1)

theorem block_order (m : ℕ) (c : ℂ) (h : q = u+v) :
    input m c (slots h) ∘ (⟨u,by omega⟩ : Fin (q+1)).cycleRange =
      blockRows q m u c := by
  let k : Fin (q+1) := ⟨u,by omega⟩
  funext i
  obtain ⟨j,rfl⟩ := k.cycleRange.symm.surjective i
  change input m c (slots h) (k.cycleRange (k.cycleRange.symm j)) = _
  rw [Equiv.apply_symm_apply]
  cases j using Fin.cases with
  | zero =>
    rw [Fin.cycleRange_symm_zero]
    simp [blockRows,k,input]
  | succ j =>
    rw [Fin.cycleRange_symm_succ]
    obtain ⟨a,rfl⟩ := (slots h).symm.surjective j
    cases a with
    | inl i =>
      rw [input_first,Fin.succAbove_of_castSucc_lt _ _ (by
        simp [k,Fin.lt_def,slots_left])]
      simp [blockRows,slots_left]
    | inr j =>
      rw [input_second,Fin.succAbove_of_le_castSucc _ _ (by
        simp [k,Fin.le_def,slots_right])]
      simp only [blockRows,Fin.val_succ,slots_right]
      rw [if_neg (by omega),if_neg (by omega),show u+j.val+1-u-1=j.val by omega]

end FQHEResearch.Exciton
