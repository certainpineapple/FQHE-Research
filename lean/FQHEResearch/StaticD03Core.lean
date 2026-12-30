import FQHEResearch.StaticD03Sectors

/-! The polar occupation words have precisely the required particle
numbers, momenta, and no middle orbitals. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
noncomputable section

variable {s d e : ℕ}

theorem deficit_le {x : Word s} (h : Weight d x) (i : Fin s) : deficit (x i) ≤ d+s := by
  rw [← sum_deficit h]
  exact Finset.single_le_sum (f := fun j => deficit (x j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _)

theorem ledger_join (N : ℕ) (x : Word 3) (z : Word 2) :
    ledger (join N x z) = ledger x + ledger (mirror N ∘ z) := by
  change ((Finset.univ.val.map (Sum.inl : Fin 3 → Five) +
    Finset.univ.val.map (Sum.inr : Fin 2 → Five)).map _) = _
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map]
  rfl

theorem join_legal (x : Word 3) (z : Word 2) :
    ∀ᶠ N : ℕ in atTop, legal N (join N x z) := by
  filter_upwards [eventually_all.mpr fun i => left_eventual (x i)] with N h k
  cases k with
  | inl i => exact (h i).1
  | inr j => exact valid_mirror N _

theorem join_core {x : Word 3} {z : Word 2} (hx : Weight d x) (hz : Weight e z) :
    ∀ᶠ N : ℕ in atTop, core (N+2) (d+3) (e+2) (ledger (join N x z)) := by
  filter_upwards [eventually_all.mpr fun i => left_eventual (z i),
    eventually_ge_atTop (d+e+6)] with N h hN
  have hL : (ledger x).filter (· ≤ d+3) = ledger x := by
    apply Multiset.filter_eq_self.mpr
    intro a ha
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    exact deficit_le hx i
  have hR : (ledger (mirror N ∘ z)).filter (· ≤ d+3) = 0 := by
    apply Multiset.filter_eq_nil.mpr
    intro a ha
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
    have hi := mirror_deficit (h i).1
    have hi' := deficit_le hz i
    change ¬ deficit (mirror N (z i)) ≤ d+3
    omega
  have hu : (ledger x).sum = d+3 := sum_deficit hx
  have hv : (ledger (mirror N ∘ z)).sum + (e+2) = 2*(N+2) := by
    change (∑ i, deficit (mirror N (z i))) + _ = _
    rw [← sum_deficit hz, ← Finset.sum_add_distrib]
    simp only [mirror_deficit (h _).1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [core, ledger_join, Multiset.filter_add, hL, hR, add_zero, Multiset.sum_add,
    Multiset.card_add, ledger_card, ledger_card, Fintype.card_fin, Fintype.card_fin, hu]
  omega

end
end FQHEResearch.StaticD03.Sphere