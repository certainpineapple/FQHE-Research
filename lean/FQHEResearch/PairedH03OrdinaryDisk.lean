import FQHEResearch.PairedH03ReadJet

/-! The entire two-alphabet family obeys (V.4), including its critical
and nonreal specializations. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal JainA02TargetClusterOrder JainA05LocalOrders

variable {N : ℕ} {r : Sites N} {t : ℂ} {ρ : Fin (N+1) → Fin (N+1)}
  {F G : P N}

open Graph

variable {a b d : ℕ}

theorem local_scale (t : ℂ) (e : Coloring N a b) (r : Sites N) :
    let T := (cluster r).map e.toEmbedding
    paint (C (t/2-1)) (tagVars e) T (T ∩ blueSet a b) ∈ J r 18 := by
  let T := (cluster r).map e.toEmbedding
  have hc : T.card = 6 := by unfold T; rw [card_map,cluster_card]
  have ht : (T ∩ (T ∩ blueSet a b)).card ≤ T.card := card_le_card inter_subset_left
  apply relative_power
  apply lower _ (paint_order _ (Subset.refl T) (together_map e _ _))
  rw [hc] at ht ⊢
  interval_cases hi : (T ∩ (T ∩ blueSet a b)).card <;> decide

theorem ordinary_contact (N : ℕ) (t : ℂ) (Q : Poly (PairVar a b)) : Contact t (ordinary N t Q) := by
  apply read_average _ _ (ordinary_sym Q)
  intro r ρ h e _
  have hd : directed t e ∈ J r 18 := by
    apply directed_order
    have hu : ((cluster r).map e.toEmbedding ∩ blueSet a b).card ≤ (cluster r).card := by
      exact (card_le_card inter_subset_left).trans (card_map e.toEmbedding).le
    rw [cluster_card] at hu ⊢
    interval_cases hi : ((cluster r).map e.toEmbedding ∩ blueSet a b).card <;> decide
  apply read_product h hd
  by_cases hc : 3 ≤ ((cluster r).map e.toEmbedding ∩ blueSet a b).card
  · obtain ⟨P,hP⟩ := directed_leading t e r
    apply read_congr h hP
    exact read_product h (local_scale t e r) (local_response t e h hc) P
  have he : directed t e ∈ J r 19 := by
    apply directed_order
    rw [cluster_card]
    interval_cases hi : ((cluster r).map e.toEmbedding ∩ blueSet a b).card <;> decide
  exact read_congr (G:=0) h (by rwa [sub_zero]) (by simp [readSum])

theorem ordinary_mem {Q : Poly (PairVar a b)} (hQ : IsHomogeneous Q d) (N : ℕ) (t : ℂ) :
    ordinary N t Q ∈ disk N (Graph.cost (a+b) b+d) t :=
  ⟨ordinary_grade hQ,(ordinary_residual N t Q).1,(ordinary_residual N t Q).2,
    ordinary_contact N t Q⟩

end FQHEResearch.PairedH03
