import FQHEResearch.JainA08Forward
import FQHEResearch.JainA08AllOrders
import FQHEResearch.JainA08GraphSpin
import FQHEResearch.JainA08GraphBasis

/-! Paper I, §§22–23. A second proof of the squeezing conjecture.
The weighted-edge bound applies to every subset. The residual pairing
upper bound and an explicit graph basis take the place of Eq. (13). -/

namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08Singlets
open FQHEResearch.JainA08Forward
open FQHEResearch.JainA08AllOrders
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA02AllHigher
open FQHEResearch.JainActualSubsetDegree

variable {h r N n : ℕ}

theorem state_all_orders (e : Vertex h r ≃ Fin (N+1)) (p : ℕ) (hp : 1 ≤ p)
    (S : Finset (Fin (N+1))) (o : Fin (N+1)) (ho : o ∈ S) (hs : 2 ≤ S.card) :
    state e p ∈ relativeIdeal o S (subsetMinimum p S.card - S.card) := by
  have he := all_cut_remultiply 1 p S.card (by decide) hp hs
  simp only [Nat.sub_self,Nat.zero_mul,Nat.sub_zero] at he
  rw [← he]
  apply relative_mul _ _ _ _ _ _ (Delta_pow_relative_order S o ho _)
  apply Submodule.sum_mem
  intro σ _
  apply term_order
  let T := S.map (e.trans σ).symm.toEmbedding
  have ht : T.card = S.card := Finset.card_map _
  change subsetMinimum 1 S.card - S.card ≤ internal T
  rcases (show S.card = 2*(S.card/2) ∨ S.card = 2*(S.card/2)+1 by omega) with h | h
  · exact ((congrArg (fun a => subsetMinimum 1 a - a) h).trans (even_minimum _)).le.trans
      (internal_even T _ (ht.trans h))
  · exact ((congrArg (fun a => subsetMinimum 1 a - a) h).trans (odd_minimum _)).le.trans
      (internal_odd T _ (ht.trans h))

theorem graph_squeezed (hN : N+1 = 2*n) (hn : 2 ≤ n)
    (p : ℕ) (hp : 1 ≤ p) (i : Layers n) :
    graph hN p i ∈ squeezedSinglets hN p := by
  have hz : AlgebraicZero n p (graph hN p i) := graph_mem hN p hp i
  refine mem_of_orders hN hn hp hz.parity hz.fluxDegree (state_raise _ _) ?_ ?_
  · have he := state_euler (frame hN i) p hp
    rw [row_size] at he
    exact he
  · intro S hs _ o ho
    exact state_all_orders (frame hN i) p hp S o ho hs

/-- The reverse inclusion from the graph basis, independently of
the section curve and the projected-state dimension computation. -/
theorem graph_kernel_le (hN : N+1 = 2*n) (hn : 2 ≤ n) (p : ℕ) (hp : 1 ≤ p) :
    algebraicZeroSpace N n p hN ≤ squeezedSinglets hN p := by
  intro f hf
  let b := graphBasis hN p hp
  let x : algebraicZeroSpace N n p hN := ⟨f,hf⟩
  change x.val ∈ squeezedSinglets hN p
  have hx := congrArg (algebraicZeroSpace N n p hN).subtype (b.sum_repr x)
  rw [map_sum] at hx
  rw [← show _ = x.val from hx]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul]
  apply Submodule.smul_mem
  change (graphBasis hN p hp i).val ∈ _
  rw [graphBasis_apply]
  exact graph_squeezed hN hn p hp i

theorem original_graph_count (hN : N+1 = 2*n) (hn : 2 ≤ n) (p : ℕ) (hp : 1 ≤ p) :
    squeezedSinglets hN p = algebraicZeroSpace N n p hN ∧
    Module.finrank ℂ (squeezedSinglets hN p) = (N+1+2)/4 := by
  have he := le_antisymm (squeezed_le_algebraic hN hn hp) (graph_kernel_le hN hn p hp)
  refine ⟨he,?_⟩
  rw [he,graph_finrank hN p hp]
  omega

end FQHEResearch.JainA08Graph
