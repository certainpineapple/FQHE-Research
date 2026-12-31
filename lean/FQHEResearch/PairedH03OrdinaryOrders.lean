import FQHEResearch.PairedH03Ordinary

/-! The cluster inequalities for all ordinary disk polynomials. No
restriction on individual orbital degrees is imposed. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

variable {S : Finset (Fin (N+1))} {o : Fin (N+1)} {d : ℕ}

theorem directed_order (t : ℂ) (e : Coloring N a b)
    (hd : d ≤ Graph.cost S.card (S.map e.toEmbedding ∩ blueSet a b).card) :
    directed t e ∈ relativeIdeal o S d := by
  apply relative_power
  have hg := paint_order (B:=blueSet a b) (C (t/2-1)) (subset_univ _) (together_map e S o)
  rw [card_map] at hg
  exact lower hd hg

theorem ordinary_order (Q : Poly (PairVar a b))
    (hd : ∀ i ≤ S.card, d ≤ Graph.cost S.card i) :
    ordinary N t Q ∈ relativeIdeal o S d := by
  apply Submodule.sum_mem
  intro e _
  apply Ideal.mul_mem_right
  apply directed_order
  exact hd _ ((card_le_card inter_subset_left).trans ((card_map e.toEmbedding).le))

theorem ordinary_residual (N : ℕ) (t : ℂ) (Q : Poly (PairVar a b)) :
    JainA05LocalKernel.Residual (ordinary N t Q) ∧ sixth (ordinary N t Q) := by
  refine ⟨⟨ordinary_sym Q,?_,?_,?_⟩,?_⟩
  all_goals
    intro S o hs _
    apply ordinary_order
    rw [hs]
    intro i hi
    interval_cases i <;> decide

theorem directed_leading (t : ℂ) (e : Coloring N a b) (r : Sites N) :
    let T := (cluster r).map e.toEmbedding
    ∃ Q : P N, directed t e - paint (C (t/2-1)) (tagVars e) T (T ∩ blueSet a b)*Q ∈
      relativeIdeal (r 0) (cluster r) 19 := by
  let T := (cluster r).map e.toEmbedding
  have hc : T.card = 6 := by unfold T; rw [card_map,cluster_card]
  have hb : 18 ≤ Graph.cost T.card (T ∩ blueSet a b).card := by
    have hu : (T ∩ blueSet a b).card ≤ T.card := card_le_card inter_subset_left
    rw [hc] at hu ⊢
    interval_cases hi : (T ∩ blueSet a b).card <;> decide
  obtain ⟨Q,hQ⟩ := leading (C (t/2-1)) (subset_univ T) (together_map e _ (r 0))
    (by omega) (blueSet a b)
  exact ⟨Q,relative_power _ _ _ (lower (Nat.succ_le_succ hb) hQ)⟩

end FQHEResearch.PairedH03
