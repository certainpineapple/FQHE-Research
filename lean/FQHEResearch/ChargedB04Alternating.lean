import FQHEResearch.ChargedB04Sequence

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

open Equiv Equiv.Perm
variable {q : ℕ}

/-- Determinant of differential operators, acting on the full electron
polynomial before taking any collision coefficients. -/
noncomputable def alt (D : Fin (q+1) → Row) (H : Poly q) : Poly q :=
  ∑ σ : Perm (Fin (q+1)), ((sign σ : ℤ):ℂ) • full (D ∘ σ) H

private theorem relabel {I : Type*} (A B C : I → ℂ[X]) (r : Fin (q+1) → I)
    (l : List (Fin (q+1))) (H : Poly q) :
    chargedQPSecondRowsApply A B C r l H =
      run (fun j=>(A (r j),B (r j),C (r j))) l H := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [chargedQPSecondRowsApply,run_cons,ih]
    rfl

/-- Expansion of the actual occupied wedge determinant. This also
fixes the row orientation without an unspecified sign. -/
theorem projected_alt {I : Type*} [Fintype I] [DecidableEq I]
    (A B C : I → ℂ[X]) (r : Fin (q+1) → I) (H : Poly q) :
    chargedQPProjectOnList A B C (chargedQPWedgeTensor (chargedQPOccupiedMatrix r))
      (List.finRange (q+1)) H =
      alt (fun j=>(A (r j),B (r j),C (r j))) H := by
  classical
  unfold chargedQPProjectOnList alt
  simp only [chargedQPWedgeTensor,Matrix.det_apply,Units.smul_def,zsmul_eq_mul,
    Matrix.submatrix_apply,id,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_eq_single (r ∘ σ)]
  · simp only [Function.comp_apply,chargedQPOccupiedMatrix,if_true,Finset.prod_const_one,
      mul_one,MvPolynomial.smul_eq_C_mul]
    rw [relabel]
    rfl
  · intro u _ hu
    have hx : ∃ i, r (σ i)≠u i := by
      by_contra! hx
      exact hu (funext fun i=>(hx i).symm)
    obtain ⟨i,hi⟩ := hx
    have hz : (∏ j, chargedQPOccupiedMatrix r (σ j) (u j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [chargedQPOccupiedMatrix,hi]
    rw [hz,mul_zero,map_zero,zero_mul]
  · simp

theorem alt_duplicate (D : Fin (q+1) → Row) (H : Poly q)
    {i j : Fin (q+1)} (hne : i ≠ j) (he : D i = D j) :
    alt D H = 0 := by
  let r := Function.update (id : Fin (q+1) → Fin (q+1)) i j
  have hr : r i = r j := by simp [r,hne.symm]
  have hd : (fun k=>((D (r k)).1,(D (r k)).2.1,(D (r k)).2.2)) = D := by
    funext k
    change D (r k)=D k
    by_cases h : k=i
    · subst k
      simpa [r] using he.symm
    · simp [r,h]
  have ht : chargedQPWedgeTensor (chargedQPOccupiedMatrix r) = 0 := by
    funext u
    apply Matrix.det_zero_of_row_eq hne
    funext k
    simp only [Matrix.submatrix_apply,id,chargedQPOccupiedMatrix,hr]
  have hv := projected_alt (fun j=>(D j).1) (fun j=>(D j).2.1) (fun j=>(D j).2.2) r H
  rw [hd,ht,chargedQPProjectOnList_zeroTensor] at hv
  exact hv.symm

private theorem update_comp (D : Fin (q+1) → Row) (i : Fin (q+1))
    (d : Row) (σ : Perm (Fin (q+1))) :
    Function.update D i d ∘ σ = Function.update (D ∘ σ) (σ.symm i) d := by
  funext j
  by_cases h : j = σ.symm i
  · subst j
    rw [Function.comp_apply,Equiv.apply_symm_apply,Function.update_self,Function.update_self]
  · have hh : σ j ≠ i := fun he=>h (σ.eq_symm_apply.mpr he)
    simp [Function.update_of_ne,h,hh]

noncomputable def replaceRow (D : Fin (q+1) → Row) (i : Fin (q+1)) (H : Poly q) :
    Row →ₗ[ℂ] Poly q where
  toFun d := alt (Function.update D i d) H
  map_add' d e := by
    simp only [alt,update_comp,full_update,slot_add,smul_add,Finset.sum_add_distrib]
  map_smul' c d := by
    simp only [alt,update_comp,full_update,slot_smul,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _=>smul_comm _ _ _

theorem replace_duplicate (D : Fin (q+1) → Row) (H : Poly q)
    {i j : Fin (q+1)} (hne : j ≠ i) : replaceRow D i H (D j)=0 := by
  apply alt_duplicate _ _ hne
  simp [Function.update_of_ne,hne]

theorem alt_electron (a : Axis) (P m : ℕ) (D : Fin (q+1) → Row)
    (H : Poly q) (hH : electron a P H = 0) :
    electron a (P+m) (alt D H) =
      ∑ i, replaceRow D i H (rotate a P m (D i)) := by
  simp only [replaceRow,LinearMap.coe_mk,AddHom.coe_mk,alt,map_sum,map_smul,
    full_electron,hH,map_zero,add_zero,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Fintype.sum_equiv σ
  intro i
  rw [update_comp,σ.symm_apply_apply]
  rfl

end FQHEResearch.SingleQP
