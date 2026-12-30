import FQHEResearch.LaughlinE05Finite

namespace FQHEResearch.LaughlinE05
open PowerSeries
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℚ R] {H : PowerSeries R} {L r : ℕ}

theorem nat_unit {n : ℕ} (hn : 0 < n) : IsUnit (n : R) := by
  have h : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')
  simpa only [map_natCast] using h.map (algebraMap ℚ R)

def classes (H : PowerSeries R) (r L i : ℕ) : R := coeff R (L+i) (H^r)

/-- Commutativity of g_{L+1}g_L forces v_{L+1} = 0. -/
theorem endpoint (hr : 2 ≤ r) (ha : Acts H ((mk 1)^r) (classes H r L)) :
    classes H r L (L+1) = 0 := by
  have h := ha.pow r
  have hrs : 2 ≤ r*r :=
    hr.trans ((Nat.mul_one r).ge.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨m,hm⟩ : ∃ m, r*r = m+1+1 := ⟨r*r-2,by omega⟩
  rw [← pow_mul,hm] at h
  have h₁ := acts_coeff h 0 (L+1)
  have h₂ := acts_coeff h 1 L
  rw [Nat.zero_add] at h₁
  rw [show 1+L = L+1 by omega] at h₂
  have he : (((m+1+(L+1)).choose (m+1) : R)) * classes H r L (L+1) =
      ((m+1+L).choose (m+1) : R) * classes H r L (L+1) := by
    rw [← h₁, ← h₂, classes, classes, Nat.add_zero, mul_comm]
    rfl
  replace he := sub_eq_zero.mpr he
  rw [← sub_mul, show m+1+(L+1) = (m+1+L)+1 by omega,
    Nat.choose_succ_succ', Nat.cast_add, add_sub_cancel_right] at he
  exact (nat_unit (Nat.choose_pos (by omega : m ≤ m+1+L))).mul_right_eq_zero.mp he

theorem classes_zero (hr : 2 ≤ r) (ha : Acts H ((mk 1)^r) (classes H r L))
    (i : ℕ) (hi : L < i) : classes H r L i = 0 := by
  induction i, hi using Nat.le_induction with
  | base => exact endpoint hr ha
  | succ i _ ih =>
    obtain ⟨n,he⟩ : ∃ n, r = n+1 := ⟨r-1, by omega⟩
    have h := ha
    rw [he] at h
    have ht := acts_coeff h i 1
    rw [← he,ih,mul_zero] at ht
    exact (nat_unit (Nat.choose_pos (by omega : n ≤ r))).mul_right_eq_zero.mp ht.symm

end
end FQHEResearch.LaughlinE05
