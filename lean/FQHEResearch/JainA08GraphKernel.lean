import FQHEResearch.JainA08GraphPolynomial
import FQHEResearch.JainA02TargetClusterOrder

/-! All symmetrized graph states satisfy the full physical clustering kernel. -/

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA02DeltaRelativeMinimum
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainA02AlgebraicZeroUpper

variable {h r N : ℕ}

theorem term_order (e : Vertex h r ≃ Fin (N+1)) (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (c : ℕ) (hc : c ≤ internal (S.map e.symm.toEmbedding)) :
    term e ∈ relativeIdeal o S c := by
  let T := S.map e.symm.toEmbedding
  have mem (u : Vertex h r) (hu : u ∈ T) : e u ∈ S := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
    simpa using hi
  rw [relative_order_iff, order_iff_scale_dvd]
  apply dvd_trans (pow_dvd_pow (Polynomial.X : Polynomial (P N)) hc)
  unfold internal term raw
  simp only [← Finset.prod_pow_eq_pow_sum, map_prod, map_pow, map_sub]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset T _ _ (Finset.subset_univ T))
  apply Finset.prod_dvd_prod_of_dvd
  intro u hu
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset T _ _ (Finset.subset_univ T))
  apply Finset.prod_dvd_prod_of_dvd
  intro v hv
  apply pow_dvd_pow_of_dvd
  rw [centered_scaled_X, centered_scaled_X]
  simp only [collapseCluster, if_pos (mem u hu), if_pos (mem v hv), add_sub_add_left_eq_sub,
    ← mul_sub]
  exact dvd_mul_right _ _

theorem residual_order (e : Vertex h r ≃ Fin (N+1)) (S : Finset (Fin (N+1)))
    (o : Fin (N+1)) (hs : 2 ≤ S.card) (ht : S.card ≤ 5) :
    G e ∈ relativeIdeal o S (physicalCut 1 S.card) := by
  apply Submodule.sum_mem
  intro σ _
  apply term_order
  let T := S.map (e.trans σ).symm.toEmbedding
  have he : T.card = S.card := Finset.card_map _
  change physicalCut 1 S.card ≤ internal T
  rcases (show S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 by omega) with
    h₂ | h₃ | h₄ | h₅
  · rw [h₂]; exact Nat.zero_le _
  · rw [h₃]; exact internal_odd T 1 (he.trans h₃)
  · rw [h₄]; exact internal_even T 2 (he.trans h₄)
  · rw [h₅]; exact internal_odd T 2 (he.trans h₅)

theorem state_order (e : Vertex h r ≃ Fin (N+1)) (p : ℕ) (hp : 1 ≤ p)
    (S : Finset (Fin (N+1))) (o : Fin (N+1)) (ho : o ∈ S)
    (hs : 2 ≤ S.card) (ht : S.card ≤ 5) :
    state e p ∈ relativeIdeal o S (physicalCut p S.card) := by
  have h := relative_mul S o _ _ _ _ (Delta_pow_relative_order S o ho (p-1))
    (residual_order e S o hs ht)
  have he := cut_remultiply 1 p S.card (by decide) hp hs (by omega)
  simp only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero] at he
  rw [he] at h
  exact h

theorem state_in_kernel (e : Vertex h r ≃ Fin (N+1)) (p : ℕ) (hp : 1 ≤ p) :
    AlgebraicZero (1 + 2*h + r) p (state e p) := by
  have hc := Fintype.card_congr e
  rw [card_vertex, Fintype.card_fin] at hc
  refine ⟨hc.symm, parity e p, flux e p hp, ?_, ?_, ?_, ?_⟩
  all_goals
    intro S o hs ho
    have H := state_order e p hp S o ho (by omega) (by omega)
    simpa [physicalCut, hs] using H

end FQHEResearch.JainA08Graph
