import FQHEResearch.StaticD06Raise
import FQHEResearch.StaticD01Weights

/-! The weighted jets in (D.2). With ζ = √2 ξ and Z = √2 w,
each coefficient contributes 2^(a+b) and the center Gaussian moment c!.
The Jacobian for w is accounted for in the contact scale. -/

namespace FQHEResearch.StaticD06
noncomputable section

def weighted (F : Series) (a b c : ℕ) :=
  (2:ℝ)^(a+b) * c.factorial * (F a b c)^2

def jetSum (p : ℕ) (H : Series) :=
  ∑ a ∈ Finset.range p, ∑ b ∈ Finset.range (p-a), ∑ c ∈ Finset.range 3, H a b c

def jetEnergy (p j : ℕ) (x : Amplitude) :=
  (StaticD01.planeWeight p / 2) * jetSum p (weighted (wave j x)) / j.factorial

theorem weighted_wave (j : ℕ) (x : Amplitude) (a b c : ℕ) :
    weighted (wave j x) a b c =
      (lead j x)^2 * weighted (mon j 0 0) a b c +
      (nextJet j x)^2 * weighted (mon (j+1) 1 0) a b c +
      (x 2)^2 * weighted (mon (j+2) 0 2) a b c +
      (x 2)^2 * weighted (mon (j+2) 2 0) a b c := by
  unfold weighted
  rw [wave_coeff]
  unfold mon
  split_ifs <;> first | omega | ring

theorem jetSum_mon (p r s t : ℕ) (ht : t < 3) :
    jetSum p (weighted (mon r s t)) =
      if r+s < p then (2:ℝ)^(r+s) * t.factorial else 0 := by
  simp only [jetSum, weighted, mon, ite_and, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
    mul_ite, mul_zero, mul_one, ← Finset.ite_sum_zero, Finset.sum_ite_eq',
    Finset.mem_range, if_pos ht]
  split_ifs <;> first | rfl | omega

theorem jetSum_wave (p j : ℕ) (x : Amplitude) :
    jetSum p (weighted (wave j x)) =
    (lead j x)^2 * jetSum p (weighted (mon j 0 0)) +
    (nextJet j x)^2 * jetSum p (weighted (mon (j+1) 1 0)) +
    (x 2)^2 * jetSum p (weighted (mon (j+2) 0 2)) +
    (x 2)^2 * jetSum p (weighted (mon (j+2) 2 0)) := by
  simp only [jetSum, weighted_wave, Finset.sum_add_distrib, Finset.mul_sum]

theorem jets_to_gram {p j : ℕ} (hj : j < p) (x : Amplitude) :
    jetSum p (weighted (wave j x)) = single p j x := by
  rw [jetSum_wave, jetSum_mon _ _ _ _ (by decide), jetSum_mon _ _ _ _ (by decide),
    jetSum_mon _ _ _ _ (by decide), jetSum_mon _ _ _ _ (by decide), single_eq]
  simp only [Nat.add_zero, if_pos hj, show j+1+1 < p ↔ j+2 ≤ p-1 by omega,
    show j+2 < p ↔ j+2 ≤ p-1 by omega, show j+2+2 < p ↔ j+4 ≤ p-1 by omega]
  unfold lead nextJet
  split_ifs <;> first | omega | (norm_num [Nat.factorial, pow_add]; ring)

theorem pair_contact {p j : ℕ} (hj : j < p) (x : Amplitude) :
    jetEnergy p j x = scale p * single p j x / j.factorial := by
  rw [jetEnergy, jets_to_gram hj, StaticD01.planeWeight, scale]
  ring

theorem pair_cutoff {p j : ℕ} (hj : p ≤ j) (x : Amplitude) :
    jetEnergy p j x = 0 := by
  rw [jetEnergy, jetSum_wave, jetSum_mon _ _ _ _ (by decide), jetSum_mon _ _ _ _ (by decide),
    jetSum_mon _ _ _ _ (by decide), jetSum_mon _ _ _ _ (by decide)]
  split_ifs <;> first | omega | ring

end
end FQHEResearch.StaticD06
