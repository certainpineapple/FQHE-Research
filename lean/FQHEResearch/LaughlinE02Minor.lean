import FQHEResearch.LaughlinE02SchurTest

/-! Transition from the Schur coefficients to the centered orbital tests. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {a A B : ℕ} {d : ℤ}

def transition (a A : ℕ) (d : ℤ) : Matrix (Label a A d) (Label a A d) ℂ :=
  Matrix.of fun p q => coeff (tag p) (minor (probe ℂ A) q)

theorem north_transition (a A : ℕ) (d : ℤ) :
    northMatrix a A d * schurWindow a A d = mult a • transition a A d := by
  ext p q
  rw [mul_apply, smul_apply, smul_eq_mul, transition, of_apply, ← test_schur p q _ (by
    intro n hn; exact if_neg (not_lt.mpr hn))]
  apply Finset.sum_congr rfl
  intro x _
  rw [probe_select, mul_comm]
  rfl

theorem transition_entry (p q : Label a A d) :
    transition a A d p q =
      ∑ σ : Perm (Fin a), parity σ * select p (powers q σ 1) := by
  rw [transition, of_apply, minor_coeff]
  simp_rw [probe_select]

theorem transition_real (p q : Label a A d) :
    star (transition a A d p q) = transition a A d p q := by
  rw [transition_entry, star_sum]
  apply Finset.sum_congr rfl
  intro σ _
  unfold parity select
  split <;> simp

theorem powers_rev (q : Label a A d) : powers q Fin.revPerm 1 = center q := by
  funext i
  simp only [powers, center, cols, shifted, one_mul, Perm.one_apply, Fin.revPerm_apply, Fin.val_rev]
  omega

theorem transition_hit (p q : Label a A d) (h : moment (center p) ≤ moment (center q))
    (σ : Perm (Fin a)) (hs : select p (powers q σ 1) ≠ 0) :
    σ = Fin.revPerm ∧ p = q := by
  have he : mark (powers q σ 1) = tag p := by
    unfold select at hs
    split at hs
    · next h' => exact h'.2
    · contradiction
  have hm := (moment_eq he).trans_le h
  let f : Exp a := fun i => i.rev.val
  let τ := σ.trans Fin.revPerm
  have hf : Antitone f := by
    intro i j hij; simp only [f, Fin.val_rev]; omega
  have hp : powers q σ 1 = (f ∘ τ) + cols q := by
    funext i
    simp only [powers, f, τ, Function.comp_apply, Pi.add_apply, Equiv.trans_apply,
      Fin.revPerm_apply, Fin.rev_rev, Perm.one_apply]
  have hh : center q = f + cols q := by rw [← powers_rev q]; rfl
  rw [hp, hh] at hm
  have hr := moment_min hf (cols_strict q) τ hm
  have hσ : σ = Fin.revPerm := by
    ext i
    simpa only [f, τ, Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply,
      Fin.rev_rev] using congrFun hr i
  rw [hσ, powers_rev] at he
  exact ⟨hσ, tag_injective he.symm⟩

theorem transition_diagonal (q : Label a A d) :
    transition a A d q q = parity (Fin.revPerm (n := a)) := by
  rw [transition_entry, Finset.sum_eq_single Fin.revPerm]
  · simp [powers_rev, select, center_lt q, tag]
  · intro σ _ h
    exact mul_eq_zero_of_right _ (by
      by_contra hh; exact h (transition_hit q q le_rfl σ hh).1)
  · simp

theorem transition_off (p q : Label a A d) (h : moment (center p) ≤ moment (center q))
    (hpq : p ≠ q) : transition a A d p q = 0 := by
  rw [transition_entry]
  apply Finset.sum_eq_zero
  intro σ _
  exact mul_eq_zero_of_right _ (by
    by_contra hh; exact hpq (transition_hit p q h σ hh).2)

end FQHEResearch.Laughlin.Boson
