import FQHEResearch.ChargedB03Sites

/-! Split off exactly the two selected centers or singletons in an
even Vandermonde. The complementary product stays nonzero on the
four-site diagonal, in either orientation of the selected pair. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02Eq15Product JainA02Eq14Symmetry

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

theorem separate {α : Type} [Fintype α] [DecidableEq α]
    (f : α → MvPolynomial I ℂ) (π : I → I) (S : Finset α)
    (hn : ∀ x, x ∉ S → rename π (f x) ≠ 0) :
    ∃ R, rename π R ≠ 0 ∧ ∏ x, f x = (∏ x ∈ S, f x) * R := by
  refine ⟨∏ x ∈ Sᶜ, f x,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun x hx => hn _ (Finset.mem_compl.mp hx))
  · exact (Finset.prod_mul_prod_compl S f).symm

theorem separate_pair (f : Fin m → I) (π : I → I)
    (a b : Fin m) (hab : a ≠ b) (n : ℕ)
    (hc : ∀ x y, x ≠ y → π (f x) = π (f y) →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a)) :
    ∃ R : MvPolynomial I ℂ, rename π R ≠ 0 ∧
      (∏ e : CenterEdge m, (X (f e.val.2)-X (f e.val.1))^(2*n)) =
        (X (f b)-X (f a))^(2*n)*R := by
  let g (e : CenterEdge m) := (X (f e.val.2)-X (f e.val.1) : MvPolynomial I ℂ)^(2*n)
  have hn (e : CenterEdge m) (he : e ∉ ({sortedEdge a b hab} : Finset _)) :
      rename π (g e) ≠ 0 := by
    unfold g
    rw [map_pow,map_sub,rename_X,rename_X]
    apply pow_ne_zero
    apply (generic_diff_prime _ _ _).ne_zero
    intro h
    apply he
    rw [Finset.mem_singleton]
    have hne : e.val.1 ≠ e.val.2 := edge_ne e
    rcases hc _ _ hne h with ⟨h1,h2⟩|⟨h1,h2⟩
    · subst a b
      exact (sortedEdge_true e).symm
    · subst a b
      rw [sortedEdge_swap]
      exact (sortedEdge_true e).symm
  obtain ⟨R,hR,hg⟩ := separate g π _ hn
  refine ⟨R,hR,?_⟩
  rw [Finset.prod_singleton] at hg
  have he : g (sortedEdge a b hab) = (X (f b)-X (f a))^(2*n) := by
    unfold g sortedEdge
    split
    · rfl
    · dsimp only
      rw [pow_mul,pow_mul,show (X (f a)-X (f b) : MvPolynomial I ℂ)^2 =
        (X (f b)-X (f a))^2 by ring]
  rw [he] at hg
  exact hg

end FQHEResearch.SingleHole
