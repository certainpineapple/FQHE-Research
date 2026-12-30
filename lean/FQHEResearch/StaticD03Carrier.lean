import FQHEResearch.StaticD03Moments
import FQHEResearch.StaticD01Weights

/-! Pair transport in the pole chart, with t = 1/N.
The common holomorphic factor of the two spinors contributes
(1−t² ξ² w̄²)^(N+1−max(a,c)). Keeping this product cancels the two
individual exponential factors before taking any limit. -/

namespace FQHEResearch.StaticD03.Chart
open Filter Topology
noncomputable section

/-- Coefficient of X^k in (1−X)^a (1+X)^c. -/
def signs (a c k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (-1:ℝ)^j * a.choose j * c.choose (k-j)

theorem signs_zero (a c : ℕ) : signs a c 0 = 1 := by simp [signs]

/-- Each common pair has cost t after absorbing the large binomial. -/
def common (m j : ℕ) (t : ℝ) :=
  (-t)^j * falling 1 1 m j t / Nat.factorial j

theorem common_cont (m j : ℕ) : Continuous (common m j) :=
  (((continuous_id.neg).pow j).mul (falling_cont 1 1 m j)).div_const _

theorem common_flux {m j N : ℕ} (hn : 0 < N) (hb : m+j ≤ N+1) :
    common m j (1/N) = (N+1-m).choose j * (-(1/(N:ℝ))^2)^j := by
  rw [common, falling_flux hn (by simpa using hb), one_mul,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hf := Nat.factorial_pos j
  rw [neg_pow ((1/(N:ℝ))^2), neg_pow (1/(N:ℝ)), ← pow_mul, Nat.mul_comm 2 j,
    pow_mul, div_pow, one_pow]
  field_simp
  ring

def carrier (a c k : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range (k/2+1), common (max a c) j t *
    (t^(k-2*j) * signs (max a c-c) (max a c-a) (k-2*j))

theorem carrier_cont (a c k : ℕ) : Continuous (carrier a c k) :=
  continuous_finset_sum _ fun _ _ =>
    (common_cont _ _).mul ((continuous_id.pow _).mul continuous_const)

theorem carrier_zero (a c k : ℕ) : carrier a c k 0 = if k = 0 then 1 else 0 := by
  unfold carrier
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · by_cases h : k = 0
    · simp [common, falling_zero, signs_zero, h]
    · simp [common, h]
  · intro j _ hj
    simp [common, hj]

/-- The multiplier peculiar to the p = 2 spherical TK convention. -/
def ratio (p : ℕ) (t : ℝ) := if p = 2 then (1+t)/(1+2*t)^2 else 1

theorem ratio_regular (p : ℕ) : ContinuousAt (ratio p) 0 := by
  unfold ratio
  split_ifs
  · apply ContinuousAt.div <;> first | fun_prop | norm_num
  · exact continuousAt_const

theorem ratio_zero (p : ℕ) : ratio p 0 = 1 := by simp [ratio]

theorem ratio_flux (N : ℕ) (hn : 0 < N) :
    ratio 2 (1/N) = StaticD01.tkRatio N := by
  rw [ratio, if_pos rfl, StaticD01.tkRatio]
  field_simp
  ring

end
end FQHEResearch.StaticD03.Chart