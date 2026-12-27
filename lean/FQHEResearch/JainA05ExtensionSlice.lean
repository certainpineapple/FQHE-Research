import FQHEResearch.JainA05ExtensionLeading

/-! The spectator is placed above the degrees of every relabelled
base polynomial. Moving it into an internal position then gives zero
at the selected coefficient. -/

open MvPolynomial
namespace FQHEResearch.JainA05Extension
open JainA02RelativeIdeal JainA05RankStability.Exterior

variable {N r : ℕ}

noncomputable def splitEquiv (e : NewSite N r) : P N ≃ₐ[ℂ] Nested 0 r :=
  (renameEquiv ℂ e).trans (sumAlgEquiv ℂ (Fin (0+1)) (Fin (r+1)))

theorem split_in (e : NewSite N r) (f : P r) :
    splitEquiv e (rename (inIdx e) f) = C f := by
  change separate e _ = _
  rw [separate,rename_rename,show e ∘ inIdx e = Sum.inr by funext i; simp [inIdx]]
  exact DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ℂ _ _) f

theorem split_last (e : NewSite N r) : splitEquiv e (X (last e)) = X 0 := by
  have h : splitEquiv e (rename (outIdx e) (X 0)) = MvPolynomial.map C (X 0) := by
    change separate e _ = _
    rw [separate,rename_rename,show e ∘ outIdx e = Sum.inl by funext i; simp [outIdx]]
    exact DFunLike.congr_fun (sumAlgEquiv_comp_rename_inl ℂ _ _) (X 0)
  rw [rename_X,map_X] at h
  exact h

theorem split_inner (e : NewSite N r) (i) : splitEquiv e (X (inIdx e i)) = C (X i) := by
  rw [← rename_X,split_in]

def topIndex (r p L : ℕ) := (r+1)*(10*p+1)+L

theorem seed_slice (e : NewSite N r) (p L : ℕ) (f : P r) :
    coefficient e (point (topIndex r p L)) (seed e p L f) = f := by
  have H := ((leading_C f).prod Finset.univ (10*p+1)).pow 0 L
  simp only [map_zero, sub_zero, Finset.card_univ, Fintype.card_fin,zero_add] at H
  change coeff _ (splitEquiv e _) = f
  simp only [seed,base,crossing,map_mul,map_prod,map_pow,map_sub,split_in,split_last,split_inner]
  exact H.1

noncomputable def height (e : NewSite N r) (p : ℕ) (f : P r) :=
  (Finset.univ.sup fun σ : Equiv.Perm (Fin (N+1)) =>
    degreeOf 0 (splitEquiv e (rename σ (base e p f)))) + 1

theorem moved_slice (e : NewSite N r) (p : ℕ) (f : P r) (σ : Equiv.Perm (Fin (N+1)))
    (hs : σ (last e) ≠ last e) :
    coefficient e (point (topIndex r p (height e p f)))
      (rename σ (seed e p (height e p f) f)) = 0 := by
  let d := point (topIndex r p (height e p f))
  let g := splitEquiv e (rename σ (base e p f))
  have hg : degreeOf 0 g < height e p f := Nat.lt_succ_of_le
    (Finset.le_sup (f := fun τ : Equiv.Perm (Fin (N+1)) => degreeOf 0 (splitEquiv e (rename τ (base e p f))))
      (Finset.mem_univ σ))
  have hz : coeff d g = 0 := by
    by_contra hn
    have ht := monomial_le_degreeOf 0 (mem_support_iff.mpr hn)
    simp only [d,point,Finsupp.single_eq_same,topIndex] at ht
    omega
  obtain ⟨i,hi⟩ := other e _ hs
  change coeff d (splitEquiv e (rename σ _)) = 0
  rw [seed,map_mul,map_mul,map_pow,rename_X,← hi,map_pow,split_inner,← map_pow,coeff_C_mul]
  exact mul_eq_zero_of_right _ hz

end FQHEResearch.JainA05Extension
