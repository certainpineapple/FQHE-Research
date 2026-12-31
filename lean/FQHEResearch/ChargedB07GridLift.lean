import FQHEResearch.ChargedB07GridMap

/-! Symmetrize the graph times a split coefficient polynomial.
On the prescribed diagonal each summand is zero or the same grouped
product. The identity permutation always gives the latter. -/

open MvPolynomial
namespace FQHEResearch.TwoHoles.Grid
open JainA02GroupingShiftBridge

variable {k b a c : ℕ} {I : Type}

abbrev Poly (k b : ℕ) := MvPolynomial (V k b) ℂ

noncomputable def liftSum (e : V k b ≃ I) (P : Poly k b) : MvPolynomial I ℂ :=
  ∑ σ : Equiv.Perm (V k b), rename (σ.trans e) (raw k b * P)

theorem lift_sym (e : V k b ≃ I) (P : Poly k b) (π : Equiv.Perm I) :
    rename π (liftSum e P) = liftSum e P := by
  let τ := (e.trans π).trans e.symm
  rw [liftSum,map_sum,← Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ => rename (σ.trans e) (raw k b * P))]
  refine Finset.sum_congr rfl ?_
  intro σ _
  rw [rename_rename]
  have he : π ∘ (σ.trans e) = (Equiv.mulLeft τ σ).trans e := by
    funext u
    change π (e (σ u)) = e (e.symm (π (e (σ u))))
    rw [e.apply_symm_apply]
  rw [he]

theorem lift_higher (e : V k b ≃ I) (P : Poly k b) (e' : I ≃ V a c) (h : k < a) :
    rename (merge ∘ e') (liftSum e P) = 0 := by
  rw [liftSum,map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [rename_rename,map_mul,Function.comp_assoc,← Equiv.coe_trans,too_many _ h,zero_mul]

def symmetric (T : RPoly k b) := ∀ (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin b)),
  rename (Sum.map σ τ) T = T

noncomputable def matched (k b : ℕ) : Finset (Equiv.Perm (V k b)) := by
  classical
  exact Finset.univ.filter fun σ : Equiv.Perm (V k b) =>
    rename (merge ∘ σ) (raw k b) ≠ 0

theorem matched_pos (k b : ℕ) : 0 < (matched k b).card := by
  apply Finset.card_pos.mpr
  exact ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,grouped_ne _ _⟩⟩

theorem lift_read (e : V k b ≃ I) (P : Poly k b)
    {T : RPoly k b} (hp : rename merge P = T) (ht : symmetric T) :
    rename (merge ∘ e.symm) (liftSum e P) =
      (matched k b).card • (grouped k b * T) := by
  classical
  rw [liftSum,map_sum]
  rw [← Finset.sum_const]
  unfold matched
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  have he : merge ∘ e.symm ∘ (σ.trans e) = merge ∘ σ := by
    funext u
    simp
  rw [rename_rename,Function.comp_assoc,he,map_mul]
  split
  · rename_i h
    obtain ⟨r,s,hrs⟩ := relabelling σ h
    rw [hrs,← rename_rename,← rename_rename,hp,ht]
    exact congrArg (fun q => q*T) (grouped_sym r s)
  · rename_i h
    rw [not_ne_iff.mp h,zero_mul]

end FQHEResearch.TwoHoles.Grid
