import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic

/-! A simultaneous image of the row spaces of all angular-momentum
blocks has dimension at most the sum of their individual ranks. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Module LinearMap Matrix

variable {D : Type} [Fintype D] {I J : D → Type}
  [∀ d, Fintype (I d)] [∀ d, Fintype (J d)]
  {V : Type} [AddCommGroup V] [Module ℂ V]

def readRows (A : ∀ d, Matrix (I d) (J d) ℂ) (h : ∀ d, J d → V) :
    (∀ d, Submodule.span ℂ (Set.range (A d).row)) →ₗ[ℂ] V where
  toFun f := ∑ d, ∑ j, (f d).val j • h d j
  map_add' f g := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [smul_smul, Finset.smul_sum]

theorem readRows_rank (A : ∀ d, Matrix (I d) (J d) ℂ) (h : ∀ d, J d → V) :
    finrank ℂ (range (readRows A h)) ≤ ∑ d, (A d).rank := by
  have ht := LinearMap.finrank_range_le (readRows A h)
  rw [Module.finrank_pi_fintype] at ht
  simp_rw [Matrix.rank_eq_finrank_span_row]
  exact ht

theorem readRows_mem (A : ∀ d, Matrix (I d) (J d) ℂ) (h : ∀ d, J d → V)
    (c : ∀ d, I d → ℂ) :
    (∑ d, ∑ i, ∑ j, (c d i * A d i j) • h d j) ∈ range (readRows A h) := by
  let w (d : D) := ∑ i, c d i • (A d).row i
  have hw (d : D) : w d ∈ Submodule.span ℂ (Set.range (A d).row) :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self i)))
  refine ⟨fun d => ⟨w d,hw d⟩, ?_⟩
  change ∑ d, ∑ j, w d j • h d j = _
  apply Finset.sum_congr rfl
  intro d _
  simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Matrix.row]
  exact Finset.sum_comm

end FQHEResearch.LaughlinE03