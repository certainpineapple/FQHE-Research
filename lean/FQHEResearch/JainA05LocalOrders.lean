import FQHEResearch.JainA05LocalOrdersSplit

/-! Paper I, §9. The local differential span obeys all the clustering
orders, for every number of variables and every positive integer p. -/

namespace FQHEResearch.JainA05LocalOrders
open JainA02RelativeIdeal JainA02PhysicalH0 JainA05LocalRows JainA05Alternant
open JainA05LocalKernel JainA05RankStability.Exterior

variable {N p : ℕ}

theorem U_order (hp : 1 ≤ p) {f : P N} (hf : f ∈ U N p)
    (S : Finset (Fin (N+1))) (hs : 2 ≤ S.card) (h5 : S.card ≤ 5)
    (o : Fin (N+1)) (ho : o ∈ S) : f ∈ relativeIdeal o S (cutoff p S.card) := by
  by_cases h : S = Finset.univ
  · subst S
    rw [Finset.card_univ,Fintype.card_fin] at hs h5 ⊢
    exact U_full_order hp (by omega) (by omega) hf o
  have hlt : S.card < N+1 := by
    have H := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)
    simpa using H
  let r := S.card - 1
  have hr : S.card = r+1 := by unfold r; omega
  obtain ⟨q,e,he,hall⟩ := exists_split S hr hlt
  obtain ⟨i,rfl⟩ := hall o ho
  rw [hr]
  apply recover e
  intro d
  apply relative_rename (inIdx e) (S := Finset.univ) (fun j _ => he j)
  exact U_full_order hp (by omega) (by omega) (coefficient_U e d hp hf) i

theorem U_le_K (q p : ℕ) (hp : 1 ≤ p) : U q p ≤ K q p := by
  intro f hf
  refine ⟨U_statistics hp hf,?_⟩
  intro S hS
  have hs := (Finset.mem_filter.mp hS).2
  exact U_order hp hf S hs.1 hs.2

end FQHEResearch.JainA05LocalOrders
