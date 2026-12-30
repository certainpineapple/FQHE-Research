import FQHEResearch.ChargedC01Labels

/-! The ordinary and marked families have a simultaneous realization
in the capped space with the full extraction certificate. -/

namespace FQHEResearch.ChargedC01
open JainA05LocalRows JainA02RelativeIdeal JainA02FluxBasis
noncomputable section

variable {S : Finset ℂ} {q m a p : ℕ}

theorem short_family (hp : 1 ≤ p) (hm : m+S.card+4 ≤ q+1) (ha : a ≤ m) (hs : 0 ∉ S) :
    ∃ f : Label S q m a → P q, LinearIndependent ℂ f ∧
      ∀ i, f i ∈ (U q p ⊓ FluxSpace q (p*q+m) : Submodule ℂ (P q)) ∧
        Short S p m a (f i) := by
  have hq : a ≤ q+1 := by omega
  choose f hf he using records hp hm hq ha hs
  refine ⟨f,independent_of_triangular (fun i : Label S q m a => i.1.val) f ?_,hf⟩
  intro i
  obtain ⟨l,hl,hl'⟩ := triangular hp hm hq i
  refine ⟨reader hp hm l,?_,fun j hj hne => ?_⟩
  · rw [he]; exact hl
  · rw [he]; exact hl' j hj hne

theorem label_card (S : Finset ℂ) (q m a : ℕ) :
    Fintype.card (Label S q m a) =
      ∑ r ∈ Finset.range (a+1), S.card.choose r * (2*(m-r+2)).choose (q+1-r) := by
  rw [Fintype.card_sigma,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.card_prod,chargedWedgeIndex_card]
  simp [Poles,Finset.card_powersetCard]

end
end FQHEResearch.ChargedC01
