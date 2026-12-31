import FQHEResearch.ChargedF06Shift

/-! Paper IV, F06. Read the short exterior tensor on the translated
coefficient indices. The degree cutoff on the retained side is unchanged. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA05RankStability.Exterior JainA02RelativeIdeal

variable {n c q r p t L J D : ℕ}

private theorem external_sum (e : Layout (2*n) (r+1) (q+1)) (p : ℕ) (hn : 2 ≤ n)
    (hj : 0 < J) (hjl : J ≤ L) (hc : c = p*(r+1)+J) (u : List ℕ+)
    (hu : degreeWord u < L) (hd : degreeWord u < c)
    (S : BlockRows (2*n) (r+1)) (a : Exp q) :
    coeff (constantExp q (L-J)+a)
      (detOn (adjusted L (degreeWord u) ∘ base n p ∘ outside e S) (outWord q (r+1) p u)) =
      ∑ T : Wedge (n+c) (q+1), word (laurentDown n c p) u T.val (S.valᶜ.map (embed n c)) *
        coeff a (JainA05LocalRows.localDet p (fun i => clearedPair p q J (pick T i))) := by
  rw [external_short e p hn hj hjl hc u hu hd,coeff_W,coeff_sum]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro T hT
    have hz : T.card ≠ q+1 := fun h => hT ⟨⟨T,h⟩,rfl⟩
    simp only [wedgeDet,dif_neg hz,smul_zero,coeff_zero]
  · intro T
    rw [coeff_smul,smul_eq_mul,wedgeDet,dif_pos T.property]
    rfl

theorem short_column (e : Layout (2*n) (r+1) (q+1)) (p : ℕ) (hn : 2 ≤ n)
    (hj : 0 < J) (hjl : J ≤ L) (hc : c = p*(r+1)+J)
    (ht : t+(r+1)-p*(r+1).choose 2 < n) (u : List ℕ+)
    (hu : degreeWord u < L) (hd : degreeWord u < c) (a : Exp q) :
    wordColumn e p t L (constantExp q (L-J)+a) u =
      external p q J (fun T : Wedge (n+c) (q+1) => fullTerm p u (internal n r p t) T.val) a := by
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
    rw [external_sum e p hn hj hjl hc u hu hd,Finset.sum_smul,Finset.smul_sum]
    have hi : projectIn n r p t u (f S)ᶜ =
        homogeneousComponent t (detOn (base n p ∘ inside S) (inWord r p u)) := by
      rw [projectIn,show (f S)ᶜ = S.val from compl_compl _,wedgeDet_apply]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hi,show (f S)ᶜ = S.val from compl_compl _]
    simp only [f,smul_smul]
    congr 1
    ring

theorem short_measure (e : Layout (2*n) (r+1) (q+1)) (p : ℕ) (hn : 2 ≤ n)
    (hj : 0 < J) (hjl : J ≤ L) (hc : c = p*(r+1)+J) (hlc : L ≤ c)
    (ht : t+(r+1)-p*(r+1).choose 2 < n) (hL : L = D+1) (a : Exp q) :
    (∑ d ∈ Finset.range L, ∑ u ∈ compositions d, amplitude p u •
      wordColumn e p t L (constantExp q (L-J)+a) u) =
      orderedMeasure n c q r p t D J a := by
  subst L
  simp only [orderedMeasure,external,orderedTensor,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hw : degreeWord u < D+1 := (degreeWord_composition _ _ hu).trans_lt (Finset.mem_range.mp hd)
  rw [short_column e p hn hj hjl hc ht u hw (hw.trans_le hlc) a,external,Finset.smul_sum]
  exact Finset.sum_congr rfl fun T _ => smul_comm _ _ _

end FQHEResearch.OrderJump
