import FQHEResearch.StaticD07Rational

/-! Exact rational margins for the D04 2/5 large-M threshold.
Both alternatives suffice for the original numerical bound after
binding the physical error estimate. They do not assume the bound
on the physical operator itself. -/
namespace FQHEResearch.StaticD07
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def tkGapQ : ℚ := 54130344250743 / 935358180945625
def tkMarginQ : ℚ := 2 * (tkGapQ - 5787/100000)

/-- Use the original pair norm 9/2 but the generous cutoff L=4. -/
theorem tk_gate_196_L4 :
    Gate (2/3:ℝ) (7/12:ℝ) 1170 4 tkMarginQ 9 4 10 196 := by
  have h : checkQ (2/3) (7/12) 1170 4 tkMarginQ 9 4 10 196 := by
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (checkQ_iff _ _ _ _ _ _ _ _ _).mp h

/-- Alternatively use the conservative norm bound 8 and the
actual TK cutoff L=3. -/
theorem tk_gate_196_L3 :
    Gate (2/3:ℝ) (7/12:ℝ) 2080 4 tkMarginQ 9 3 10 196 := by
  have h : checkQ (2/3) (7/12) 2080 4 tkMarginQ 9 3 10 196 := by
    decide +kernel
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (checkQ_iff _ _ _ _ _ _ _ _ _).mp h

theorem tk_margin_cast : (tkMarginQ:ℝ)/2=(tkGapQ:ℝ)-5787/100000 := by
  unfold tkMarginQ tkGapQ
  norm_num

theorem tk_error_L4 {M : ℕ} (hM : 200≤M) :
    error 1170 4 (a (2/3:ℝ) 9 10 (M-4)) (y (7/12:ℝ) 9 4 10 (M-4))
      < (tkGapQ:ℝ) - 5787/100000 := by
  have h := tk_gate_196_L4.tail (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (show 196≤M-4 by omega)
  have H := h.strict (by norm_num) (by norm_num) (by norm_num)
  rwa [tk_margin_cast] at H

theorem tk_error_L3 {M : ℕ} (hM : 200≤M) :
    error 2080 4 (a (2/3:ℝ) 9 10 (M-4)) (y (7/12:ℝ) 9 3 10 (M-4))
      < (tkGapQ:ℝ) - 5787/100000 := by
  have h := tk_gate_196_L3.tail (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (show 196≤M-4 by omega)
  have H := h.strict (by norm_num) (by norm_num) (by norm_num)
  rwa [tk_margin_cast] at H

end
end FQHEResearch.StaticD07
