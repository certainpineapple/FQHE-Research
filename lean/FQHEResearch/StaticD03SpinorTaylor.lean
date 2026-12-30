import FQHEResearch.StaticD03Binomial
import FQHEResearch.StaticD03ChartJet

/-! Coefficientwise cancellation before passing to the planar limit. -/

namespace FQHEResearch.StaticD03.Chart
open Polynomial
noncomputable section

theorem frame_product {N a c : ℕ} (hm : max a c ≤ N+1) (t : ℝ) :
    (1 + C t * X)^(N+1-a) * (1 - C t * X)^(N+1-c) =
    (1 + C (-(t^2)) * X^2)^(N+1-max a c) *
      ((1-C t * X)^(max a c-c) * (1+C t * X)^(max a c-a)) := by
  have he : 1 + C (-(t^2)) * X^2 = (1 + C t * X) * (1 - C t * X) := by
    rw [map_neg, map_pow]
    ring
  rw [he, mul_pow, show N+1-a = N+1-max a c + (max a c-a) by omega,
    show N+1-c = N+1-max a c + (max a c-c) by omega, pow_add, pow_add]
  ring

theorem carrier_flux {N a c k : ℕ} (hn : 0 < N) (hk : max a c + k/2 ≤ N+1) :
    ((1 + C (1/(N:ℝ)) * X)^(N+1-a) * (1 - C (1/(N:ℝ)) * X)^(N+1-c)).coeff k =
      carrier a c k (1/N) := by
  rw [frame_product (by omega), even_product _ _ _ _ (by omega), carrier]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [signs_coeff, common_flux hn (by omega)]

theorem carrier_limit (a c k : ℕ) :
    Filter.Tendsto (fun N : ℕ =>
      ((1 + C (1/(N:ℝ)) * X)^(N+1-a) * (1 - C (1/(N:ℝ)) * X)^(N+1-c)).coeff k)
      Filter.atTop (nhds (if k = 0 then 1 else 0 : ℝ)) := by
  rw [← carrier_zero a c k]
  apply ((carrier_cont a c k).continuousAt.tendsto.comp
    tendsto_one_div_atTop_nhds_zero_nat).congr'
  filter_upwards [Filter.eventually_ge_atTop (max a c + k + 1)] with N hN
  exact (carrier_flux (by omega : 0 < N) (by omega : max a c + k/2 ≤ N+1)).symm

end
end FQHEResearch.StaticD03.Chart