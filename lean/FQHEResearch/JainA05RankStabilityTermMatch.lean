import FQHEResearch.JainA05RankStabilityExternalMatch

/-! Paper I, §11. Each physical power word contributes precisely
the cleared B01 projection of its exterior tensor term. -/

open MvPolynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02RelativeIdeal

variable {n c q r p t L : ℕ}

private theorem external_sum (e : Layout (2*n) (r+1) (q+1)) (p : ℕ) (hn : 2 ≤ n)
    (hc : c = p*(r+1)+L) (u : List ℕ+) (hu : degreeWord u < L)
    (S : BlockRows (2*n) (r+1)) (a : Exp q) :
    coeff a (detOn (adjusted L (degreeWord u) ∘ base n p ∘ outside e S) (outWord q (r+1) p u)) =
      ∑ T : Wedge (n+c) (q+1), word (laurentDown n c p) u T.val (S.valᶜ.map (embed n c)) *
        coeff a (JainA05LocalRows.localDet p (fun i => clearedPair p q L (pick T i))) := by
  rw [external_match e p hn hc u hu,coeff_sum]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro T hT
    have hz : T.card ≠ q+1 := fun h => hT ⟨⟨T,h⟩,rfl⟩
    simp only [wedgeDet,dif_neg hz,smul_zero,coeff_zero]
  · intro T
    rw [coeff_smul,smul_eq_mul,wedgeDet,dif_pos T.property]
    rfl

noncomputable def wordColumn (e : Layout (2*n) (r+1) (q+1)) (p t L : ℕ) (a : Exp q)
    (u : List ℕ+) : P r :=
  ∑ S : BlockRows (2*n) (r+1), orientation S.val •
    coeff a (detOn (adjusted L (degreeWord u) ∘ base n p ∘ outside e S) (outWord q (r+1) p u)) •
      homogeneousComponent t (detOn (base n p ∘ inside S) (inWord r p u))

theorem term_match (e : Layout (2*n) (r+1) (q+1)) (p : ℕ) (hn : 2 ≤ n)
    (hc : c = p*(r+1)+L) (ht : t+(r+1)-p*(r+1).choose 2 < n)
    (u : List ℕ+) (hu : degreeWord u < L) (a : Exp q) :
    wordColumn e p t L a u =
      external p q L (fun T : Wedge (n+c) (q+1) => fullTerm p u (internal n r p t) T.val) a := by
  let f (S : BlockRows (2*n) (r+1)) := S.valᶜ
  have hf : Function.Injective f := by
    intro S T h
    exact Subtype.ext (compl_inj_iff.mp h)
  have hproj (S) : (∑ A, word (up n) u A S • internal n r p t A) = projectIn n r p t u S :=
    (projectIn_word ht u S).symm
  simp only [wordColumn, external, fullTerm, hproj, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Fintype.sum_of_injective f hf _ _ ?_ ?_
  · intro B hB
    have hz : Bᶜ.card ≠ r+1 := fun h => hB ⟨⟨Bᶜ,h⟩,compl_compl B⟩
    simp only [projectIn,wedgeDet,dif_neg hz,map_zero,smul_zero,Finset.sum_const_zero]
  · intro S
    rw [external_sum e p hn hc u hu,Finset.sum_smul,Finset.smul_sum]
    have hi : projectIn n r p t u (f S)ᶜ =
        homogeneousComponent t (detOn (base n p ∘ inside S) (inWord r p u)) := by
      rw [projectIn,show (f S)ᶜ = S.val from compl_compl _,wedgeDet_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hi,show (f S)ᶜ = S.val from compl_compl _]
    simp only [f,smul_smul]
    congr 1
    ring

end FQHEResearch.JainA05RankStability.Exterior
