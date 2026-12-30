import FQHEResearch.LaughlinE05Euler

namespace FQHEResearch.LaughlinE05
open PowerSeries Finset
open FQHEResearch.LaughlinE04 (Capped)
noncomputable section

variable {R : Type} [CommRing R] {E H : PowerSeries R} {b L s : ℕ}

theorem reduced_sum (hb : 0 < b) :
    (∑ i ∈ range (b+1), coeff R i (reduced (b+1) ((1-X)^(b+1)))) = 0 := by
  have he := add_pow (-1 : R) 1 b
  simp only [neg_add_cancel,zero_pow hb.ne',one_pow,mul_one] at he
  simp only [reduced_binomial,coeff_C_mul,coeff_one_sub_pow,← mul_sum,← he,mul_zero]

theorem reduced_acts {v : ℕ → R} (h : Acts E ((1-X)^(b+1)) v) (i j : ℕ) :
    coeff R j (reduced (b+1) E) * v i =
      coeff R j (reduced (b+1) ((1-X)^(b+1))) * v (i+j) := by
  rw [reduced_coeff,reduced_coeff,mul_assoc,h.coeff_eq,← mul_assoc]

variable [Algebra ℚ R]

/-- Descend from H^(s+1) to H^s. This works even at the first
index L+b, where the naive convolution with E needs g_{L-1}. -/
theorem drop_power (hb : 0 < b) (hc : Capped E (b+1)) (he : E*H = 1)
    (ha : Acts E ((1-X)^(b+1)) (classes H (s+1) L))
    (n : ℕ) (hn : L+b ≤ n) : coeff R n (H^s) = 0 := by
  have hf : coeff R n (reduced (b+1) E * H^(s+1)) = 0 := by
    have hh : Capped (reduced (b+1) E) b := reduced_capped hc
    rw [capped_convolution hh _ (by omega)]
    refine Eq.trans ?_ (mul_eq_zero_of_left (reduced_sum (R := R) hb)
      (classes H (s+1) L (n-L)))
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    have h := reduced_acts ha (n-L-j) j
    rw [show n-L-j+j = n-L by omega, classes,
      show L+(n-L-j) = n-j by omega] at h
    exact h
  apply (nat_unit (by omega : 0 < s*(b+1)+n)).mul_right_eq_zero.mp
  rw [← reduced_coeff_mul he,hf,mul_zero]

theorem drop_all (hb : 0 < b) (hc : Capped E (b+1)) (he : E*H = 1)
    (s L : ℕ) (ha : Acts E ((1-X)^(b+1)) (classes H (s+2) L))
    (n : ℕ) (hn : L+b*(s+1) ≤ n) : coeff R n H = 0 := by
  induction s generalizing L with
  | zero =>
    simp only [Nat.zero_add, mul_one] at hn
    simpa only [pow_one] using drop_power hb hc he (s := 1) ha n hn
  | succ s ih =>
    have hz : classes H (s+2) (L+b) = 0 := by
      funext i
      exact drop_power hb hc he (s := s+2) ha _ (by omega)
    apply ih (L+b)
    · rw [hz]
      intro i
      ext j
      simp [shifted]
    · rw [Nat.mul_succ b (s+1)] at hn
      omega

/-- At a=r all the truncation relations are already consequences
of the exterior relations. No Schur determinant calculation is needed. -/
theorem truncation_zero {r : ℕ} (hr : 2 ≤ r) (hc : Capped E r) (he : E*H = 1)
    (h0 : coeff R 0 H = 1)
    (hf : ∀ k p, L+r ≤ k →
      exterior (fun j => coeff R j H) (fun j => coeff R j (H^r)) r r k p = 0)
    (n : ℕ) (hn : L+(r-1)*(r-1) ≤ n) : coeff R n H = 0 := by
  have ha : Acts H ((mk 1)^r) (classes H r L) := by
    unfold classes
    exact top_acts H E (fun j => coeff R j (H^r)) r L he h0 hf
  have hi : Acts E ((1-X)^r) (classes H r L) :=
    ha.inv he (by rw [← mul_pow,mk_one_mul_one_sub_eq_one,one_pow])
  obtain ⟨s,rfl⟩ : ∃ s, r = s+2 := ⟨r-2,by omega⟩
  rw [show s+2-1 = s+1 by omega] at hn
  exact drop_all (b := s+1) (by omega) hc he s L hi n hn

end
end FQHEResearch.LaughlinE05
