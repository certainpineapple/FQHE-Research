import FQHEResearch.JainK01Blocks

/-! Appendix A2. Factor the three-permutation contraction exactly
when all its nonzero summands preserve the two blocks. -/

open Equiv
namespace FQHEResearch.JainK01Factor
open FQHEResearch
open JainK01Tensor JainK01Expansion JainK01Blocks JainA08Orbit

abbrev Args (t : ℕ) := Order t × Order t × Order t

variable {m n t : ℕ} (e : Split m n t)

def weld (q : Args m × Args n) : Args t :=
  (join e (q.1.1,q.2.1),join e (q.1.2.1,q.2.2.1),join e (q.1.2.2,q.2.2.2))

theorem weld_inj : Function.Injective (weld e) := by
  rintro ⟨⟨σ,π,ρ⟩,τ,α,β⟩ ⟨⟨σ',π',ρ'⟩,τ',α',β'⟩ h
  simp only [weld,Prod.mk.injEq,(join_inj e).eq_iff] at h
  obtain ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩ := h
  rfl

theorem join_sign (σ : Order m) (τ : Order n) :
    character 2 (join e (σ,τ)) = character 2 σ * character 2 τ := by
  simp only [character,join,Perm.sign_permCongr,Perm.sign_sumCongr,Units.val_mul,
    Int.cast_mul,mul_pow]

noncomputable def term (R : Fin t → MatrixRow) (a b x : Fin t → ℕ) (p : Args t) : ℂ :=
  character 2 p.1 * (character 2 p.2.1 * (character 2 p.2.2 *
    ∏ i, R (p.1 i) (a (p.2.1 i) + b (p.2.2 i)) (x i)))

theorem sum_term (R : Fin t → MatrixRow) (a b x : Fin t → ℕ) :
    triple R a b x = ∑ p, term R a b x p := by
  simp only [triple,Fintype.sum_prod_type,term,Finset.mul_sum]

theorem term_weld (R : Fin t → MatrixRow) (a b x : Fin t → ℕ) (p : Args m) (q : Args n) :
    term R a b x (weld e (p,q)) =
      term (R ∘ left e) (a ∘ left e) (b ∘ left e) (x ∘ left e) p *
      term (R ∘ right e) (a ∘ right e) (b ∘ right e) (x ∘ right e) q := by
  unfold term weld
  simp only [join_sign]
  rw [← e.prod_comp,Fintype.prod_sum_type]
  simp only [← show ∀ i, left e i = e (Sum.inl i) from fun _ => rfl,
    ← show ∀ j, right e j = e (Sum.inr j) from fun _ => rfl,join_left,join_right,
    Function.comp_apply]
  ring

theorem factor (R : Fin t → MatrixRow) (a b x : Fin t → ℕ)
    (h : ∀ p, term R a b x p ≠ 0 → p ∈ Set.range (weld e)) :
    triple R a b x =
      triple (R ∘ left e) (a ∘ left e) (b ∘ left e) (x ∘ left e) *
      triple (R ∘ right e) (a ∘ right e) (b ∘ right e) (x ∘ right e) := by
  rw [sum_term,sum_term,sum_term,Finset.sum_mul_sum,← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (weld e) (weld_inj e) _ _ ?_ ?_
  · exact fun p hp => Classical.byContradiction fun hn => hp (h p hn)
  · exact fun p => (term_weld e R a b x p.1 p.2).symm

end FQHEResearch.JainK01Factor
