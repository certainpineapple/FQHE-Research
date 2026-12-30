import FQHEResearch.LaughlinE05PairCoeff

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

theorem exTwo_le (u v d e : ℕ) : exTwo u v ≤ exTwo d e ↔ u ≤ d ∧ v ≤ e := by
  constructor
  · intro h
    exact ⟨by simpa using h 0,by simpa using h 1⟩
  · rintro ⟨h,h'⟩ i
    fin_cases i <;> simpa

theorem exTwo_sub (u v d e : ℕ) :
    exTwo d e - exTwo u v = exTwo (d-u) (e-v) := by
  ext i
  fin_cases i <;> simp

theorem shifted_pair (d e u v k : ℕ) (hu : u ≤ d+1) (hv : v ≤ e+1) :
    coeff (exTwo d e) (monomial (exTwo u v) 1 * (delta 2 * g 2 3 k)) =
      if d+e = k+1+u+v then
        (((e:ℝ)-v)-((d:ℝ)-u)) * (((d:ℝ)-u)+1) * (((e:ℝ)-v)+1) / 2 else 0 := by
  rw [coeff_monomial_mul']
  by_cases h : u ≤ d ∧ v ≤ e
  · rw [if_pos ((exTwo_le _ _ _ _).mpr h),one_mul,exTwo_sub,pair_coeff]
    simp only [exTwo_zero,exTwo_one]
    by_cases hk : d+e = k+1+u+v
    · rw [if_pos (by omega : d-u+(e-v)=k+1),if_pos hk]
      rw [Nat.cast_sub h.1,Nat.cast_sub h.2]
    · rw [if_neg (by omega : d-u+(e-v) ≠ k+1),if_neg hk]
  · rw [if_neg ((exTwo_le _ _ _ _).not.mpr h)]
    by_cases hk : d+e = k+1+u+v
    · rw [if_pos hk]
      rcases not_and_or.mp h with h | h
      · have he : (u:ℝ) = d+1 := by exact_mod_cast (show u=d+1 by omega)
        rw [he]
        ring
      · have he : (v:ℝ) = e+1 := by exact_mod_cast (show v=e+1 by omega)
        rw [he]
        ring
    · rw [if_neg hk]

end
end FQHEResearch.LaughlinE05
