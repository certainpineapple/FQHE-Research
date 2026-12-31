import FQHEResearch.StaticD05Jets
import FQHEResearch.StaticD04Ladder

/-! Exact low relative-order cutoff of the actual D.2 contact.
A power of a separation coordinate may be split into its pair
difference and the remainder. Terms above p+2 do not contribute
to any of the four cyclotron-corrected guiding jets. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {n : ℕ}

def factorWave (f : P n) (F : Wave n) : Wave n := fun s => f * F s

def pairPowerWindow (p r : ℕ) (u a t : P n) : P n :=
  ∑ k ∈ (Finset.range (r+1)).filter (fun k => k < p+3),
    (a*u)^k * t^(r-k) * (r.choose k : P n)

theorem pair_power_window_tail (p r : ℕ) (u a t : P n) :
    u^(p+3) ∣ (a*u+t)^r - pairPowerWindow p r u a t := by
  unfold pairPowerWindow
  rw [add_pow,← Finset.sum_filter_add_sum_filter_not (Finset.range (r+1))
    (fun k => k < p+3),add_sub_cancel_left]
  apply Finset.dvd_sum
  intro k hk
  have hk' : p+3 ≤ k := le_of_not_gt (Finset.mem_filter.mp hk).2
  apply dvd_mul_of_dvd_left
  apply dvd_mul_of_dvd_left
  rw [mul_pow]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hk') _

theorem contact_pair_power_window {i j : Fin n} (hne : i ≠ j)
    (p r : ℕ) (a t : P n) (F : Wave n) :
    contact i j p (factorWave ((a*(X j-X i)+t)^r) F) =
      contact i j p (factorWave (pairPowerWindow p r (X j-X i) a t) F) := by
  apply contact_congr hne
  intro s
  change (X j-X i)^(p+3) ∣
    (a*(X j-X i)+t)^r * F s - pairPowerWindow p r (X j-X i) a t * F s
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (pair_power_window_tail p r (X j-X i) a t) _

/-- Split the actual normalized packet axis into the pair difference
and a residual linear form. Only the finite window k≤p+2 is read by
the physical contact. This equality is not a quantitative bound. -/
theorem contact_axis_window {i j : Fin n} (hne : i ≠ j)
    (p r : ℕ) (v : Axis n) (F : Wave n) :
    let a : P n := C (((v j-v i)/2 : ℝ) : ℂ)
    let t := linear v - a*(X j-X i)
    contact i j p (factorWave (linear v^r) F) =
      contact i j p (factorWave (pairPowerWindow p r (X j-X i) a t) F) := by
  dsimp only
  have h := contact_pair_power_window hne p r
    (C (((v j-v i)/2 : ℝ) : ℂ))
    (linear v - C (((v j-v i)/2 : ℝ) : ℂ)*(X j-X i)) F
  have he : C (((v j-v i)/2 : ℝ) : ℂ)*(X j-X i) +
      (linear v-C (((v j-v i)/2 : ℝ) : ℂ)*(X j-X i)) = linear v := by ring
  rw [he] at h
  exact h

end
end FQHEResearch.StaticD05
