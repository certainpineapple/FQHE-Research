import FQHEResearch.StaticD05PhysicalPairWindow
import FQHEResearch.StaticD04SlotBinomialWindow
import FQHEResearch.StaticD04FixedPolynomialWindow
import FQHEResearch.StaticD05FiveBinomialTail

/-! Actual low-pair-window bound on the explicitly constructed fixed
polynomial times a normalized high separation power. No assertion is
made about unknown minimizing lifts. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

def normalizedAxisPower (v : Axis s) (n : ℕ) : P s :=
  C (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ)*linear v^n

private theorem normalized_axis_chart {i j : Fin s} (v : Axis s) (n : ℕ) :
    pairChart i j (normalizedAxisPower v n) =
      C (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ) *
      (C (pairAxisImage i j v j:ℂ)*X j+linear (pairAxisTransverse i j v))^n := by
  unfold normalizedAxisPower
  rw [map_mul,map_pow,pair_chart_linear,pair_linear_split]
  have hc : pairChart i j (C (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ)) =
      C (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ) := orthRotate_C _ _
  rw [hc]

private theorem normalized_axis_chart_grade {i j : Fin s} (v : Axis s) (n : ℕ) :
    (pairChart i j (normalizedAxisPower v n)).IsHomogeneous n := by
  unfold normalizedAxisPower
  rw [map_mul,map_pow,pair_chart_linear]
  rw [show pairChart i j (C (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ)) =
    C (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ) from orthRotate_C _ _]
  simpa only [zero_add,one_mul,mul_one] using
    (isHomogeneous_C (Fin s) (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ)).mul
      ((linear_grade (pairAxisImage i j v)).pow n)

theorem five_cross_chart_window_norm_sq {A : Finset (Fin 5)} {i j : Fin 5}
    (hA : A.card = 3) (hne : i ≠ j) (hcross : ¬ (i ∈ A ↔ j ∈ A))
    {L n : ℕ} (hLn : L ≤ n) :
    ‖slotWindow j L (pairChart i j (normalizedAxisPower (fiveAxis A) n))‖^2 =
      fiveBinomialTail L n := by
  rw [normalized_axis_chart,
    normalized_slot_window_binomial _ (pair_axis_transverse_zero _ _ _) hLn,
    five_cross_slot_sigma_any hne hcross,five_cross_slot_transverse_any hA hne hcross]
  rfl

theorem five_fixed_cross_window_bound {A : Finset (Fin 5)} {i j : Fin 5}
    (hA : A.card = 3) (hne : i ≠ j) (hcross : ¬ (i ∈ A ↔ j ∈ A)) (f : P 5) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ K : ℕ, ∀ L n : ℕ, L ≤ n →
      ‖physicalPairWindow i j L (f*normalizedAxisPower (fiveAxis A) n)‖ ≤
        C₀*((n:ℝ)+1)^K *
          Real.sqrt ((L+1:ℝ)*((n:ℝ)+1)^L*(7/12 : ℝ)^(n-L)) := by
  obtain ⟨C₀,hC,K,h⟩ := fixed_polynomial_window_bound (pairChart i j f)
  refine ⟨C₀,hC,K,?_⟩
  intro L n hLn
  rw [physical_pair_window_norm hne,map_mul]
  refine (h j L n _ (normalized_axis_chart_grade (fiveAxis A) n)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity),five_cross_chart_window_norm_sq hA hne hcross hLn]
  exact five_binomial_tail_bound L n

end
end FQHEResearch.StaticD05
