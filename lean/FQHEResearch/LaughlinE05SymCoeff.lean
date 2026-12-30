import FQHEResearch.LaughlinE05ShiftPair

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

def symMono (u v : ℕ) : P 2 :=
  monomial (exTwo u v) 1 + monomial (exTwo v u) 1

theorem sym_pair_coeff (L d e u v k : ℕ) (hd : d ≤ L) (he : e ≤ L)
    (hk : L ≤ k+2) :
    coeff (exTwo d e) (symMono u v * (delta 2 * g 2 3 k)) =
      if d+e = k+1+u+v then
        ((((d:ℝ)+e-u-v+2)^2 - 3*((u:ℝ)-v)^2) * ((e:ℝ)-d) -
            ((e:ℝ)-d)^3) / 4 else 0 := by
  unfold symMono
  rw [add_mul,coeff_add]
  by_cases h : d+e = k+1+u+v
  · have h1 : u ≤ d+1 := by omega
    have h2 : v ≤ e+1 := by omega
    have h3 : v ≤ d+1 := by omega
    have h4 : u ≤ e+1 := by omega
    rw [shifted_pair d e u v k h1 h2,shifted_pair d e v u k h3 h4,
      if_pos h,if_pos (by omega : d+e=k+1+v+u),if_pos h]
    ring
  · have h' : d+e ≠ k+1+v+u := by omega
    by_cases h1 : u ≤ d+1 ∧ v ≤ e+1 ∧ v ≤ d+1 ∧ u ≤ e+1
    · rw [shifted_pair d e u v k h1.1 h1.2.1,shifted_pair d e v u k h1.2.2.1 h1.2.2.2,
        if_neg h,if_neg h',if_neg h]
      ring
    · have hz (u v : ℕ) (hu : d+1 < u ∨ e+1 < v) :
          coeff (exTwo d e) (monomial (exTwo u v) 1 * (delta 2 * g 2 3 k)) = 0 := by
        rw [coeff_monomial_mul',if_neg]
        exact fun hh => by have := (exTwo_le _ _ _ _).mp hh; omega
      by_cases hu : d+1 < u ∨ e+1 < v
      · rw [hz u v hu]
        by_cases hv : d+1 < v ∨ e+1 < u
        · rw [hz v u hv,if_neg h]
          ring
        · rw [shifted_pair d e v u k (by omega) (by omega),if_neg h',if_neg h]
          ring
      · have hv : d+1 < v ∨ e+1 < u := by omega
        rw [hz v u hv,shifted_pair d e u v k (by omega) (by omega),if_neg h,if_neg h]
        ring

end
end FQHEResearch.LaughlinE05
