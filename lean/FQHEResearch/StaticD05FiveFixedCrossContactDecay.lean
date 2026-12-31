import FQHEResearch.StaticD05ActualContactUniform
import FQHEResearch.StaticD05FiveFixedCrossWindow
import FQHEResearch.StaticD05PairPowerWindow

/-! Cross-cluster contact of every fixed constructed local lift tends
to zero after the normalized separation power is attached. This is
a statement about fixed G only, never about M-dependent optimizers. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial StaticD07 Filter Topology
open scoped StaticD04
noncomputable section

theorem five_fixed_cross_window_sq_decay {A : Finset (Fin 5)} {i j : Fin 5}
    (hA : A.card = 3) (hne : i ≠ j) (hcross : ¬ (i ∈ A ↔ j ∈ A))
    (f : P 5) (L : ℕ) :
    Tendsto (fun n : ℕ => ‖physicalPairWindow i j L
      (f*normalizedAxisPower (fiveAxis A) n)‖^2) atTop (𝓝 0) := by
  obtain ⟨C₀,hC,K,h⟩ := five_fixed_cross_window_bound hA hne hcross f
  let b : ℝ := 7/12
  let a : ℝ := C₀^2*(L+1)*2^(2*K+L)/b^L
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (2*K+L)
    (show 0 ≤ b by norm_num [b]) (show b < 1 by norm_num [b])).const_mul a
  rw [mul_zero] at ht
  apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards [eventually_ge_atTop (max 1 L)] with n hn
  have hnL : L ≤ n := (le_max_right _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (h L n hnL) 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hsq
  have hp : ((n:ℝ)+1)^(2*K+L) ≤ (2*(n:ℝ))^(2*K+L) := by
    apply pow_le_pow_left₀ (by positivity)
    have hcast : (1:ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  refine hsq.trans ?_
  change _ ≤ a*((n:ℝ)^(2*K+L)*b^n)
  have he : C₀^2*(((n:ℝ)+1)^K)^2*
      ((L+1:ℝ)*((n:ℝ)+1)^L*b^(n-L)) =
      (C₀^2*(L+1)*b^(n-L))*((n:ℝ)+1)^(2*K+L) := by
    rw [← pow_mul,Nat.mul_comm K 2,pow_add]
    ring
  rw [show (7/12 : ℝ) = b from rfl,he]
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
  rw [mul_pow,pow_sub₀ _ (by norm_num [b] : b ≠ 0) hnL]
  unfold a
  ring

theorem five_fixed_cross_contact_decay {p : ℕ} (hp : p=1 ∨ p=2)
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
  have hb := hsum.const_mul (pairContactConstant 5 p)
  rw [mul_zero] at hb
  exact tendsto_const_nhds.squeeze' hb
    (Eventually.of_forall fun n => contact_nonneg (p:=p) i j _)
    (Eventually.of_forall fun n => actual_contact_window_bound hp hne _)

end
end FQHEResearch.StaticD05
