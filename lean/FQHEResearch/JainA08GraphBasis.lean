import FQHEResearch.JainA08GraphKernel
import FQHEResearch.JainA08GraphReadout
import FQHEResearch.JainA02FluxBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The graph basis of §23. The upper bound used here is the residual
pairing bound of A02, independent of the dimension of the projected curve. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02LinearDivision

abbrev Layers (n : ℕ) := Fin ((n+1)/2)

variable {N n : ℕ}

def remainder (i : Layers n) : ℕ := n - 2*i.val - 1

theorem row_size (i : Layers n) : 1 + 2*i.val + remainder i = n := by
  unfold remainder
  have hi := i.isLt
  omega

noncomputable def frame (hN : N+1 = 2*n) (i : Layers n) :
    Vertex i.val (remainder i) ≃ Fin (N+1) :=
  Fintype.equivOfCardEq (by rw [card_vertex, row_size, Fintype.card_fin, hN])

noncomputable def residual (hN : N+1 = 2*n) (i : Layers n) : P N := G (frame hN i)

noncomputable def graph (hN : N+1 = 2*n) (p : ℕ) (i : Layers n) : P N :=
  state (frame hN i) p

theorem graph_mem (hN : N+1 = 2*n) (p : ℕ) (hp : 1 ≤ p) (i : Layers n) :
    graph hN p i ∈ algebraicZeroSpace N n p hN := by
  have H := state_in_kernel (frame hN i) p hp
  rw [row_size] at H
  exact H

theorem triangular (hN : N+1 = 2*n) (i j : Layers n) (hlt : i < j) :
    readout (frame hN i) (residual hN j) = 0 := by
  apply above
  change i.val < j.val at hlt
  have hi := row_size i
  have hj := row_size j
  omega

theorem residual_independent (hN : N+1 = 2*n) :
    LinearIndependent ℂ (residual hN) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have H := congrArg (readout (frame hN i)) hf
    rw [map_sum, map_zero, Finset.sum_eq_single i] at H
    · rw [map_smul] at H
      exact (smul_eq_zero.mp H).resolve_right (diagonal _)
    · intro j _ hji
      rw [map_smul]
      rcases lt_or_gt_of_ne hji with hj | hj
      · rw [ih j hj, zero_smul]
      · rw [triangular hN i j hj, smul_zero]
    · exact fun he => (he (Finset.mem_univ _)).elim

/-- Division is applied to the entire linear relation before identifying
pairs. Dividing after pair substitution would lose all information for p > 1. -/
theorem graph_independent (hN : N+1 = 2*n) (p : ℕ) :
    LinearIndependent ℂ (graph hN p) := by
  letI : NoZeroDivisors (P N) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  obtain ⟨D,hD⟩ := exists_linear_division (Delta N^(p-1)) (pow_ne_zero _ (Delta_ne N))
  apply LinearIndependent.of_comp D
  have he : D ∘ graph hN p = residual hN := by
    funext i
    exact hD (residual hN i)
  rw [he]
  exact residual_independent hN

noncomputable def graphVector (hN : N+1 = 2*n) (p : ℕ) (hp : 1 ≤ p) (i : Layers n) :
    algebraicZeroSpace N n p hN := ⟨graph hN p i, graph_mem hN p hp i⟩

theorem vector_independent (hN : N+1 = 2*n) (p : ℕ) (hp : 1 ≤ p) :
    LinearIndependent ℂ (graphVector hN p hp) :=
  LinearIndependent.of_comp (algebraicZeroSpace N n p hN).subtype (graph_independent hN p)

/-- Counting by the pairing filtration, with the explicit graph states
giving all lower bounds. No independence theorem for Jain projections is used. -/
theorem graph_finrank (hN : N+1 = 2*n) (p : ℕ) (hp : 1 ≤ p) :
    Module.finrank ℂ (algebraicZeroSpace N n p hN) = (n+1)/2 := by
  let Z := algebraicZeroSpace N n p hN
  let M := p*(2*n-1)+n-2
  let J : Z →ₗ[ℂ] FluxSpace N M :=
    Z.subtype.codRestrict _ (fun f => f.prop.fluxDegree)
  have hj : Function.Injective J := fun _ _ e => Subtype.ext
    (congrArg (fun f : FluxSpace N M => f.val) e)
  letI : FiniteDimensional ℂ Z := FiniteDimensional.of_injective
    ((fluxCoeffEquiv N M).toLinearMap.comp J) ((fluxCoeffEquiv N M).injective.comp hj)
  apply le_antisymm (algebraic_zero_finrank_upper N n p hN (by omega) hp)
  simpa [Layers] using (vector_independent hN p hp).fintype_card_le_finrank

noncomputable def graphBasis (hN : N+1 = 2*n) (p : ℕ) (hp : 1 ≤ p) :
    Basis (Layers n) ℂ (algebraicZeroSpace N n p hN) := by
  letI : Nonempty (Layers n) := ⟨⟨0, by omega⟩⟩
  exact basisOfLinearIndependentOfCardEqFinrank (vector_independent hN p hp)
    (by rw [Fintype.card_fin, graph_finrank hN p hp])

theorem graphBasis_apply (hN : N+1 = 2*n) (p : ℕ) (hp : 1 ≤ p) (i : Layers n) :
    (graphBasis hN p hp i).val = graph hN p i := by
  letI : Nonempty (Layers n) := ⟨i⟩
  rw [graphBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

end FQHEResearch.JainA08Graph
