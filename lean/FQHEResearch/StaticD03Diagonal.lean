import FQHEResearch.StaticD03JetGrowth

/-! Uniform geometric decay for moving radial exponents and a
polynomial prefactor. The two unused powers may vary with flux. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter Topology StaticD01 MeasureTheory
noncomputable section

theorem geometric {f : ℕ → ℝ} (hf : Tame f) (c : ℕ) (r s : ℕ → ℕ) :
    Tendsto (fun n => f n * crossMoment c (r n) (s n) n) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := hf
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)).div_const ((1/4 : ℝ)^c)
  rw [zero_div] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_ge_atTop c,hk] with n hn h
  rw [norm_mul,Real.norm_eq_abs]
  exact (mul_le_mul h (crossMoment_bound c (r n) (s n) n) (norm_nonneg _)
    (by positivity)).trans_eq (by rw [pow_sub₀ _ (by norm_num : (1/4 : ℝ) ≠ 0) hn, mul_div_assoc,
      div_eq_mul_inv ((1/4 : ℝ)^n)])

def sizeOfPower (a : Powers) := a.z+a.bar

theorem gram_diag (u : Powers) (N c : ℕ)
    (h : sizeOfPower u ≤ 2*N+4)
    (h₁ : N-c ≤ sizeOfPower u) (h₂ : N-c ≤ 2*N+4-sizeOfPower u) :
    gram N u u = (N:ℝ)^sizeOfPower u *
      crossMoment c (sizeOfPower u-(N-c)) (2*N+4-sizeOfPower u-(N-c)) N := by
  unfold gram crossMoment
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [radial_product h h rfl, mul_pow, mul_pow]
  have he (z : ℝ) (a b : ℕ) (ha : b ≤ a) : z^a = z^b * z^(a-b) := by
    rw [← pow_add, Nat.add_sub_of_le ha]
  change (N:ℝ)^sizeOfPower u * x.val^sizeOfPower u * (1-x.val)^(2*N+4-sizeOfPower u) = _
  rw [he x.val _ _ h₁, he (1-x.val) _ _ h₂]
  ring

theorem diagonal_decay (u : ℕ → Powers) (f : ℕ → ℝ) (c : ℕ)
    (hu : ∀ᶠ n : ℕ in atTop, n-c ≤ sizeOfPower (u n) ∧ sizeOfPower (u n) ≤ n+c)
    (hf : Tame fun n => f n * f n * (n:ℝ)^sizeOfPower (u n)) :
    Tendsto (fun n => f n * f n * measure n (u n) (u n)) atTop (𝓝 0) := by
  have ht := geometric (hf.mul Tame.nat) c
    (fun n => sizeOfPower (u n)-(n-c)) (fun n => 2*n+4-sizeOfPower (u n)-(n-c))
  apply ht.congr'
  filter_upwards [hu,eventually_ge_atTop c] with n h hn
  rw [measure,if_pos rfl,mul_one,gram_diag _ n c (by omega) h.1 (by omega)]
  ring

end
end FQHEResearch.StaticD03.Sphere