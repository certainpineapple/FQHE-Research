import Mathlib.GroupTheory.Perm.Fin
import FQHEResearch.JainA05DetectorCoeff

namespace FQHEResearch.JainA05Detector
open MvPolynomial Equiv JainA02RelativeIdeal JainA05RankStability.Exterior

variable {q : ℕ}

def occupy (i : Fin (q+3)) (σ : Perm (Fin (q+1))) :=
  Perm.decomposeFin.symm (i,Perm.decomposeFin.symm (0,σ))

theorem slot_ne (j : Fin (q+1)) : j.succ.succ ≠ (1 : Fin (q+3)) :=
  fun h => Fin.succ_ne_zero _ (Fin.succ_inj.mp h)

theorem peel (F : Perm (Fin (q+3)) → ℂ)
    (h : ∀ σ : Perm (Fin (q+3)), ∀ i : Fin (q+3), i = 0 ∨ i = 1 →
      σ i ≠ 0 → σ i ≠ 1 → F σ = 0) :
    ∑ σ, F σ = ∑ ρ, (F (occupy 0 ρ) + F (occupy 1 ρ)) := by
  let G (i : Fin (q+3)) (σ : Perm (Fin (q+2))) := F (Perm.decomposeFin.symm (i,σ))
  have H (i : Fin (q+3)) (hi : i = 0 ∨ i = 1) :
      ∑ σ, G i σ = ∑ ρ, F (occupy i ρ) := by
    rw [← Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    change (∑ ρ, F (occupy i ρ)) + _ = _
    rw [add_eq_left]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro σ _
    have hm : swap 0 i j.succ.succ = j.succ.succ := by
      apply swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      rcases hi with rfl | rfl
      · exact Fin.succ_ne_zero _
      · exact slot_ne _
    apply h _ 1 (Or.inr rfl)
    · simp only [Perm.decomposeFin_symm_apply_one,Perm.decomposeFin_symm_apply_zero,hm]
      exact Fin.succ_ne_zero _
    · simp only [Perm.decomposeFin_symm_apply_one,Perm.decomposeFin_symm_apply_zero,hm]
      exact slot_ne _
  rw [← Equiv.sum_comp Perm.decomposeFin.symm,Fintype.sum_prod_type,
    Fin.sum_univ_succ,Fin.sum_univ_succ]
  change (∑ σ, G 0 σ) + ((∑ σ, G 1 σ) + ∑ j : Fin (q+1), ∑ σ, G j.succ.succ σ) = _
  rw [H 0 (Or.inl rfl),H 1 (Or.inr rfl),Finset.sum_add_distrib,add_right_inj,add_eq_left]
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro σ _
  apply h _ 0 (Or.inl rfl)
  · rw [Perm.decomposeFin_symm_apply_zero]
    exact Fin.succ_ne_zero _
  · rw [Perm.decomposeFin_symm_apply_zero]
    exact slot_ne _

theorem occupy_zero {α : Type*} (u v : α) (r : Fin (q+1) → α) (σ : Perm (Fin (q+1))) :
    prepend u v r ∘ occupy 0 σ = prepend u v (r ∘ σ) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simp [occupy]
  · simp [occupy]
  · simp [occupy]

theorem occupy_one {α : Type*} (u v : α) (r : Fin (q+1) → α) (σ : Perm (Fin (q+1))) :
    prepend u v r ∘ occupy 1 σ = prepend v u (r ∘ σ) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · simp [occupy]
  · simp [occupy]
  · simp [occupy,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (slot_ne _)]

end FQHEResearch.JainA05Detector
