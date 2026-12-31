import FQHEResearch.PairedH03Channel
import FQHEResearch.PairedH03Kernel
import FQHEResearch.PairedH03Average

/-! The full polynomial family (R.17) is in the physical critical kernel. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal JainA02RelativeOrderExact
open JainA05LocalOrders
open PairedH01 (term_order cost pairTerm)

variable {N a c : ℕ}

theorem seed_order (e : Coloring N a c) (q : Poly (PairVar a c)) {S : Finset (Fin (N+1))}
    {o} (ho : o ∈ S) {d : ℕ} (h : d ≤ cost S.card (S ∩ LeftGroup e).card) :
    seed e q ∈ relativeIdeal o S d := by
  have he : core e ∈ relativeIdeal o S (cost S.card (S ∩ LeftGroup e).card) := by
    simpa [pairTerm,core] using term_order 1 S (LeftGroup e) o ho
  unfold seed
  apply Ideal.mul_mem_right
  rw [relative_order_iff] at he ⊢
  exact fun u hu => h.trans (he u hu)

theorem seed_contact (e : Coloring N a c) (q : Poly (PairVar a c)) :
    Contact critical (seed e q) := by
  intro r ρ h
  by_cases hc : (cluster r ∩ LeftGroup e).card = 2
  · obtain ⟨z,hz⟩ := only_A h hc
    refine ⟨z * rename ρ (rename e.symm q),0,0,?_,?_⟩
    · norm_num [row,critical]
    · simp [seed,map_mul,hz,jet,mul_assoc]
  · have hh : 19 ≤ cost (cluster r).card (cluster r ∩ LeftGroup e).card := by
      have hl : (cluster r ∩ LeftGroup e).card ≤ (cluster r).card := card_le_card inter_subset_left
      rw [cluster_card] at hl ⊢
      interval_cases he : (cluster r ∩ LeftGroup e).card <;> first | contradiction | decide
    have hm := relative_rename ρ h.maps (seed_order e q (site_mem r 0) hh)
    rw [h.w₀] at hm
    exact ⟨0,0,0,by simp [row],by simpa [jet] using hm⟩

theorem average_order (q : Poly (PairVar a c)) {S : Finset (Fin (N+1))}
    {o} (ho : o ∈ S) {d : ℕ} (h : ∀ i ≤ S.card, d ≤ cost S.card i) :
    average N q ∈ relativeIdeal o S d := by
  apply Submodule.sum_mem
  intro e _
  exact seed_order e q ho (h _ (card_le_card inter_subset_left))

theorem average_in_disk {d : ℕ} {q : Poly (PairVar a c)} (hq : IsHomogeneous q d) :
    average N q ∈ disk N (6*a.choose 2 + 2*c.choose 2 + d) critical := by
  refine ⟨average_degree hq,⟨average_sym q,?_,?_,?_⟩,?_,?_⟩
  · intro S o hs ho
    apply average_order q ho
    rw [hs]; intro i hi; interval_cases i <;> decide
  · intro S o hs ho
    apply average_order q ho
    rw [hs]; intro i hi; interval_cases i <;> decide
  · intro S o hs ho
    apply average_order q ho
    rw [hs]; intro i hi; interval_cases i <;> decide
  · intro S o hs ho
    apply average_order q ho
    rw [hs]; intro i hi; interval_cases i <;> decide
  · unfold average
    exact sum_induction _ (Contact critical)
      (fun _ _ hp hq => hp.add hq) (contact_zero _) (fun e _ => seed_contact e q)

end FQHEResearch.PairedH03
