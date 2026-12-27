import FQHEResearch.JainA05RankStabilityOrderedTensor

/-! Paper I, §11. Apply B01 to the uncollected Euler expansion.
All exterior polynomial coefficients are measured. -/

namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02RelativeIdeal

variable {n c q r D p t L : ℕ}

noncomputable def orderedMeasure (n c q r p t D L : ℕ) :=
  external p q L (fun T : Wedge (n+c) (q+1) =>
    orderedTensor p D (internal n r p t) T.val)

theorem orderedMeasure_eq (e : Layout (2*n) (r+1) (q+1)) (p : ℕ) (hn : 2 ≤ n)
    (hc : c = p*(r+1)+L) (ht : t+(r+1)-p*(r+1).choose 2 < n)
    (hL : L = D+1) (a : Exp q) :
    (∑ d ∈ Finset.range L, ∑ u ∈ compositions d, amplitude p u • wordColumn e p t L a u) =
      orderedMeasure n c q r p t D L a := by
  subst L
  simp only [orderedMeasure,external,orderedTensor,Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hw : degreeWord u < D+1 := (degreeWord_composition _ _ hu).trans_lt (Finset.mem_range.mp hd)
  rw [term_match e p hn hc ht u hw a,external,Finset.smul_sum]
  exact Finset.sum_congr rfl fun T _ => smul_comm _ _ _

private theorem ordered_card (p L : ℕ) (hq : q+1+(r+1) = 2*n)
    (ht : t+(r+1)-p*(r+1).choose 2 < n) (T : Finset (Fin (2*(n+c))))
    (hT : T.card ≠ q+1) :
    orderedTensor p L (internal n r p t) T = 0 := by
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun u _ => ?_
  suffices fullTerm p u (internal n r p t) T = 0 by rw [this,smul_zero]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases h : word (laurentDown n c p) u T (b.map (embed n c)) = 0
  · rw [h,zero_smul]
  have hw := word_card _ _ h
  rw [Finset.card_map] at hw
  have hb : bᶜ.card ≠ r+1 := by
    have hc := b.card_add_card_compl
    rw [Fintype.card_fin] at hc
    omega
  rw [← projectIn_word ht]
  simp only [projectIn,wedgeDet,dif_neg hb,map_zero,smul_zero]

theorem orderedMeasure_span (hp : 1 ≤ p) (hL : L = D+1)
    (hD : D = t+(r+1)-p*(r+1).choose 2)
    (hn : (p+1)*(r+1)+L+2 ≤ n) (hq : q+1+(r+1) = 2*n) :
    Ugrade r p t ≤ Submodule.span ℂ
      (Set.range (orderedMeasure n (p*(r+1)+L) q r p t D L)) := by
  have hn' := hn
  rw [Nat.add_mul, Nat.one_mul] at hn'
  have ht : t+(r+1)-p*(r+1).choose 2 < n := by omega
  have hg (a) (ha : internal n r p t a ≠ 0) : weight rowWeight a ≤ D := by
    have h := internal_grade p t a ha
    omega
  rw [← internal_span hp t ht, orderedMeasure,external_span L (by omega) hp (by omega)]
  refine le_trans (ordered_span_le (c:=p*(r+1)+L) p (by omega : D < n) _ hg) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨T,rfl⟩
  by_cases hc : T.card = q+1
  · exact Submodule.subset_span ⟨⟨T,hc⟩,rfl⟩
  · rw [ordered_card p D hq ht T hc]
    exact Submodule.zero_mem _

end FQHEResearch.JainA05RankStability.Exterior
