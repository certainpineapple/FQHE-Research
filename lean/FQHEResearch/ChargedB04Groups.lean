import FQHEResearch.JainA02Eq15CenterBudget

/-! Paper III, B04. A coordinate version of the second grouping
argument. With an odd number of singletons there is always a
singleton equation, even if all possible pairs have been used. -/

open MvPolynomial
namespace FQHEResearch.ChargedB04Groups
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02MaximalGrouping
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02Eq15Degree
open FQHEResearch.JainA02Eq15MixedFactor
open FQHEResearch.JainA02Eq15CenterBudget
open FQHEResearch.JainA02PartitionBudget
open FQHEResearch.JainA02CollapseDegree

variable {k s a b h : ℕ}

/-- A center collects only the degrees of its own fiber. The
singleton bounds are unchanged by grouping the centers. -/
theorem restriction_degree (T : RPoly k s) (g : Fin k → Fin k)
    (hc : ∀ i, degreeOf (Sum.inl i) T ≤ a)
    (hz : ∀ t, degreeOf (Sum.inr t) T ≤ b) :
    (∀ i, degreeOf (Sum.inl i) (restriction g T) ≤ a * size g i) ∧
    (∀ t, degreeOf (Sum.inr t) (restriction g T) ≤ b) := by
  classical
  let B : Fin k ⊕ Fin s → ℕ := Sum.elim (fun _ => a) (fun _ => b)
  have hB (i) : degreeOf i T ≤ B i := by
    cases i with
    | inl i => exact hc i
    | inr t => exact hz t
  constructor
  · intro i
    apply (collapse_degree_bound (Sum.map g id) T B hB (Sum.inl i)).trans
    rw [Finset.sum_filter,Fintype.sum_sum_type]
    simp only [Sum.map_inl,Sum.map_inr,id_eq,Sum.inl.injEq,Sum.inr_ne_inl,if_false,
      Finset.sum_const_zero,add_zero,B,Sum.elim_inl]
    rw [← Finset.sum_filter]
    change (∑ _j ∈ fiber g i, a) ≤ _
    rw [Finset.sum_const,nsmul_eq_mul]
    simp [size,Nat.mul_comm]
  · intro t
    apply (collapse_degree_bound (Sum.map g id) T B hB (Sum.inr t)).trans
    rw [Finset.sum_filter,Fintype.sum_sum_type]
    simp only [Sum.map_inl,Sum.map_inr,id_eq,Sum.inl_ne_inr,Sum.inr.injEq,if_false,
      Finset.sum_const_zero,zero_add,B,Sum.elim_inr]
    rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hj
      simp [hj]
    · exact fun hn => False.elim (hn (Finset.mem_univ _))

/-- The singleton budget needs at least h+2 active groups. Any
active center can see at most h other nonempty groups. -/
theorem odd_impossible (T : RPoly k (2*h+1)) (hn : T ≠ 0)
    (hsym : ∀ σ : Equiv.Perm (Fin k), rename (Sum.map σ id) T = T)
    (hfive : ∀ i j : Fin k, i ≠ j → ∀ t : Fin (2*h+1),
      rename (collapseCenterPair i j t) T = 0)
    (hc : ∀ i, degreeOf (Sum.inl i) T ≤ 2*h)
    (hz : ∀ t, degreeOf (Sum.inr t) T + h + 2 ≤ k) : False := by
  classical
  let t : Fin (2*h+1) := ⟨0,by omega⟩
  obtain ⟨g,hG,hmax⟩ := maximal_grouping_exists T hn
  obtain ⟨Q,hQ⟩ := Eq15_product_dvd T hsym hfive g hmax
  have hnQ : Q ≠ 0 := fun he => hG (by rw [hQ,he,mul_zero])
  have hnF : Eq15Factor (s:=2*h+1) g ≠ 0 := fun he => hG (by rw [hQ,he,zero_mul])
  obtain ⟨hC,hZ⟩ := restriction_degree T g hc
    (show ∀ j, degreeOf (Sum.inr j) T ≤ k-h-2 from fun j => by have := hz j; omega)
  have hmin : h+2 ≤ (active g).card := by
    have he := hZ t
    rw [hQ,generic_degree_mul _ _ _ hnF hnQ,Eq15_singleton_degree] at he
    have := hz t
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (active g).card by omega)
  have hp : 0 < size g i := (Finset.mem_filter.mp hi).2
  have he := hC i
  rw [hQ,generic_degree_mul _ _ _ hnF hnQ,Eq15_center_degree,center_min_active_sum] at he
  have hcap : (∑ j ∈ (active g).erase i, min (size g i) (size g j)) ≤ h := by
    apply center_budget_cancel h (size g i) _ hp
    have := Nat.mul_le_mul_right (size g i-1) (show 2*h ≤ 2*h+1 by omega)
    omega
  have hsum : (∑ _j ∈ (active g).erase i, 1) ≤
      ∑ j ∈ (active g).erase i, min (size g i) (size g j) := by
    apply Finset.sum_le_sum
    intro j hj
    exact le_min hp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem hi] at hsum
  omega

end FQHEResearch.ChargedB04Groups
