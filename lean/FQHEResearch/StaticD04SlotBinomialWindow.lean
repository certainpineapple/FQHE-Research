import FQHEResearch.StaticD04SlotBinomialNorm

/-! Exact binomial low-window norm for a normal coordinate and its
transverse guiding linear form. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

private theorem slot_binomial_grade {j : Fin s} (a : ℝ) {w : Axis s}
    (hw : w j = 0) (n k : ℕ) : SlotGrade j k (slotBinomialTerm j a w n k) := by
  have hX : SlotGrade j 1 (X j) := by
    rw [X]
    simpa using (slot_grade_monomial j (Finsupp.single j 1) (1:ℂ))
  have hC : SlotGrade j 0 (C ((a:ℂ)^k*(n.choose k:ℂ))) := by
    change SlotGrade j 0 (monomial 0 ((a:ℂ)^k*(n.choose k:ℂ)))
    exact slot_grade_monomial _ _ _
  unfold slotBinomialTerm
  simpa only [mul_one,mul_zero,zero_add,add_zero] using
    slot_grade_mul hC (slot_grade_mul (slot_grade_pow hX k)
      (slot_grade_pow (linear_transverse_slot_grade hw) (n-k)))

private theorem slot_binomial_expand (j : Fin s) (a : ℝ) (w : Axis s) (n : ℕ) :
    (C (a:ℂ)*X j+linear w)^n =
      ∑ k ∈ Finset.range (n+1), slotBinomialTerm j a w n k := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [slotBinomialTerm,mul_pow,map_mul,map_pow,map_natCast]
  ring

theorem slot_window_binomial_norm_sq {j : Fin s} (a : ℝ) {w : Axis s}
    (hw : w j = 0) {L n : ℕ} (hLn : L ≤ n) :
    ‖slotWindow j L ((C (a:ℂ)*X j+linear w)^n)‖^2 =
      (n.factorial:ℝ) *
        ∑ k ∈ Finset.range (L+1), (n.choose k:ℝ)*(a^2)^k*(dot w w)^(n-k) := by
  have hs : (Finset.range (n+1)).filter (fun k => k ≤ L) =
      Finset.range (L+1) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  have he : slotWindow j L ((C (a:ℂ)*X j+linear w)^n) =
      ∑ k ∈ Finset.range (L+1), slotBinomialTerm j a w n k := by
    rw [slot_binomial_expand,slot_window_sum,← hs,Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h : k ≤ L
    · rw [if_pos h,slot_grade_window_le (slot_binomial_grade a hw n k) h]
    · rw [if_neg h,slot_grade_window_gt (slot_binomial_grade a hw n k) (lt_of_not_ge h)]
  rw [he,slot_grade_sum_norm_sq j _ _ (fun k _ => slot_binomial_grade a hw n k),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [slot_binomial_term_norm_sq a hw ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hLn)]
  ring

theorem slot_window_C_mul (j : Fin s) (L : ℕ) (c : ℂ) (f : P s) :
    slotWindow j L (C c*f) = C c*slotWindow j L f := by
  ext m
  rw [slot_window_coeff,coeff_C_mul,coeff_C_mul,slot_window_coeff]
  split_ifs <;> simp

theorem normalized_slot_window_binomial {j : Fin s} (a : ℝ) {w : Axis s}
    (hw : w j = 0) {L n : ℕ} (hLn : L ≤ n) :
    ‖slotWindow j L (C (((Real.sqrt (n.factorial:ℝ))⁻¹ : ℝ) : ℂ) *
      (C (a:ℂ)*X j+linear w)^n)‖^2 =
      ∑ k ∈ Finset.range (L+1), (n.choose k:ℝ)*(a^2)^k*(dot w w)^(n-k) := by
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [slot_window_C_mul,C_mul',norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),inv_pow,Real.sq_sqrt hn.le,
    slot_window_binomial_norm_sq a hw hLn,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]

end
end FQHEResearch.StaticD04
