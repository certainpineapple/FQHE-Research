import FQHEResearch.StaticD04AllOrderBilinearLimits
import FQHEResearch.StaticD04AllOrderUniformWindow
import FQHEResearch.StaticD05FiveFixedCrossContactDecay

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial StaticD07 Filter Topology
open scoped StaticD04
noncomputable section

theorem five_fixed_all_cross_contact_decay {p : ℕ}
    {A : Finset (Fin 5)} {i j : Fin 5}
    (hA : A.card = 3) (hne : i ≠ j) (hcross : ¬ (i ∈ A ↔ j ∈ A))
    (G : Wave 5) :
    Tendsto (fun n : ℕ =>
      contact i j p (factorWave (normalizedAxisPower (fiveAxis A) n) G)) atTop (𝓝 0) := by
  have ht (b : Pattern 5) :
      Tendsto (fun n : ℕ => ‖physicalPairWindow i j (p+2)
        (factorWave (normalizedAxisPower (fiveAxis A) n) G b)‖^2) atTop (𝓝 0) := by
    simpa only [factorWave,mul_comm] using
      five_fixed_cross_window_sq_decay hA hne hcross (G b) (p+2)
  have hsum : Tendsto (fun n : ℕ => ∑ b : Pattern 5,
      ‖physicalPairWindow i j (p+2)
        (factorWave (normalizedAxisPower (fiveAxis A) n) G b)‖^2) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun b _ => ht b)
  have hb := hsum.const_mul (allPairContactConstant 5 p)
  rw [mul_zero] at hb
  exact tendsto_const_nhds.squeeze' hb
    (Eventually.of_forall fun n => contact_nonneg (p:=p) i j _)
    (Eventually.of_forall fun n => all_contact_window_bound hne p _)


end
end FQHEResearch.StaticD05
