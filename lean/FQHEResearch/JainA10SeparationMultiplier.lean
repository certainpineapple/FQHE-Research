import FQHEResearch.JainA10SeparationOrbit
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The diagonal of the spectator multiplier in (A.7) is g_w.
All bounds are single-particle degree bounds. -/

open MvPolynomial
namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree

variable {q F m e : ℕ}

noncomputable def multiplier (w : Fin (q+1) → ℂ) (e : ℕ) : P q :=
  ∏ i, ∏ j, (X i-C (w j))^e

theorem multiplier_symmetric (w : Fin (q+1) → ℂ) (e : ℕ)
    (σ : Equiv.Perm (Fin (q+1))) : rename σ (multiplier w e) = multiplier w e := by
  simp only [multiplier,map_prod,map_pow,map_sub,rename_X,rename_C]
  exact Equiv.prod_comp σ (fun i => ∏ j, (X i-C (w j))^e)

theorem multiplier_diagonal (w : Fin (q+1) → ℂ) (e : ℕ) (o : Fin (q+1)) :
    multiplier w e - Polynomial.aeval (X o) (nodes w ((q+1)*e)) ∈
      relativeIdeal o Finset.univ 1 := by
  let I := relativeIdeal o Finset.univ 1
  let π := Ideal.Quotient.mk I
  have he (i : Fin (q+1)) : π (X i) = π (X o) := by
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span ⟨fun _ => ⟨i,Finset.mem_univ _⟩, by
      simp [relativeGenerator,diff]⟩
  apply Ideal.Quotient.eq.mp
  change π (multiplier w e) = π (Polynomial.aeval (X o) (nodes w ((q+1)*e)))
  simp only [multiplier,nodes,map_prod,map_pow,map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, he]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm]
  rfl

theorem multiplier_bound (w : Fin (q+1) → ℂ) (e : ℕ) (i : Fin (q+1)) :
    degreeOf i (multiplier w e) ≤ (q+1)*e := by
  have hb (j k : Fin (q+1)) :
      degreeOf i ((X j-C (w k))^e) ≤ e * (if i = j then 1 else 0) := by
    apply (degreeOf_pow_le _ _ _).trans
    apply Nat.mul_le_mul_left
    rw [sub_eq_add_neg, ← map_neg]
    apply (degreeOf_add_le _ _ _).trans
    simp [degreeOf_X]
  unfold multiplier
  apply (degreeOf_prod_le _ _ _).trans
  apply le_trans (Finset.sum_le_sum (fun j _ =>
    (degreeOf_prod_le i _ _).trans (Finset.sum_le_sum (fun k _ => hb j k))))
  simp

/-- The input used in (A.7) lies in the physical polynomial space. -/
theorem input_flux {v : FluxSpace q F} (hv : Channel m v) (hc : m+(q+1)*e ≤ F)
    (w : Fin (q+1) → ℂ) : v.val * multiplier w e ∈ FluxSpace q F := by
  intro i
  apply (degreeOf_mul_le i _ _).trans
  exact (Nat.add_le_add (degreeOf_le_iff.mpr (fun _ h => hv.degree h i))
    (multiplier_bound w e i)).trans hc

end FQHEResearch.JainA10Separation
