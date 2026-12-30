import FQHEResearch.StaticD03Core

/-! Converse to the support calculation. Any legal five-body occupation
with the core tag can be reordered as a product of local angular words. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Equiv
noncomputable section

theorem weight_of_sum {s d : ℕ} {x : Word s} (h : ∑ i, deficit (x i) = d+s) : Weight d x := by
  have hi (i : Fin s) : deficit (x i) + level (x i) = (x i).2+1 := by
    have := level_bound (x i)
    unfold deficit
    omega
  have he := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin s)) = _) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h] at he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at he
  change (∑ i, (x i).2) = d + ∑ i, level (x i)
  omega

def inCap (A : ℕ) (w : Five → Orb) (i : Five) := deficit (w i) ≤ A

instance (A : ℕ) (w : Five → Orb) : DecidablePred (inCap A w) := fun _ => Nat.decLe _ _

theorem cap_card (A : ℕ) (w : Five → Orb) :
    Fintype.card {i // inCap A w i} = ((ledger w).filter (· ≤ A)).card := by
  rw [Fintype.card_subtype, ledger, Multiset.filter_map, Multiset.card_map]
  rfl

theorem separate (A : ℕ) (w : Five → Orb) (h : ((ledger w).filter (· ≤ A)).card = 3) :
    ∃ σ : Perm Five, (∀ i, inCap A (w ∘ σ) (.inl i)) ∧
      ∀ j, ¬ inCap A (w ∘ σ) (.inr j) := by
  let P := inCap A w
  have hL : Fintype.card {i // P i} = 3 := (cap_card A w).trans h
  have hR : Fintype.card {i // ¬ P i} = 2 := by
    rw [Fintype.card_subtype_compl, hL]
    simp [Five]
  let a := (Fintype.equivFinOfCardEq hL).symm
  let b := (Fintype.equivFinOfCardEq hR).symm
  exact ⟨(Equiv.sumCongr a b).trans (Equiv.sumCompl P),
    fun i => (a i).property,fun j => (b j).property⟩

theorem ordered_weight {N d e : ℕ} (x : Word 3) (v : Word 2)
    (hv : ∀ j, valid N (v j)) (hl : ∀ i, deficit (x i) ≤ d+3)
    (hr : ∀ j, ¬ deficit (mirror N (v j)) ≤ d+3)
    (hc : core (N+2) (d+3) (e+2) (ledger (join N x v))) :
    Weight d x ∧ Weight e v := by
  have hL : (ledger x).filter (· ≤ d+3) = ledger x := by
    apply Multiset.filter_eq_self.mpr
    intro a ha
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact hl i
  have hR : (ledger (mirror N ∘ v)).filter (· ≤ d+3) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact hr i
  rw [core, ledger_join, Multiset.filter_add, hL, hR, add_zero, Multiset.sum_add] at hc
  have hs : (ledger (mirror N ∘ v)).sum + (ledger v).sum = 2*(N+2) := by
    change (∑ i, deficit (mirror N (v i))) + (∑ i, deficit (v i)) = _
    rw [← Finset.sum_add_distrib]
    simp [mirror_deficit (hv _)]
  refine ⟨weight_of_sum hc.2.2.2, weight_of_sum ?_⟩
  change (ledger v).sum = e+2
  omega

end
end FQHEResearch.StaticD03.Sphere