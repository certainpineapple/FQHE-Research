import FQHEResearch.StaticD03Displace

/-! D.5 in independent antiholomorphic variables. A pattern records which
particles carry a bar. At fixed spectator pattern the four coefficients
are the constant term, the mixed sum and difference, and the double bar.
Here l = p−1. -/

namespace FQHEResearch.StaticD03.Plane
open MvPolynomial JainDifferencePrime JainDifferenceParity
noncomputable section

variable {n l : ℕ} {F : Wave (n+1)} {i j : Fin (n+1)}

def Statistics (l : ℕ) (F : Wave (n+1)) : Prop :=
  ∀ (i j : Fin (n+1)), i ≠ j → ∀ s, rename (Equiv.swap i j) (F s) =
    (-1 : P (n+1))^l * F (s ∘ Equiv.swap i j)

/-- At ξ̄-degree zero the coefficients are 1, w̄, w̄². At degree one
the mixed difference remains. Degree two repeats the double-bar test. -/
def PairZero (l : ℕ) (F : Wave (n+1)) (i j : Fin (n+1)) : Prop :=
  ∀ s, if s i = s j then Vanish i j (l+1) (F s)
    else Vanish i j (l+1) (F s + F (s ∘ Equiv.swap i j)) ∧
         Vanish i j l (F s - F (s ∘ Equiv.swap i j))

def Zero (l : ℕ) (F : Wave (n+1)) : Prop :=
  ∀ i j, i ≠ j → PairZero l F i j

theorem swap_fixed {s : Pattern (n+1)} (hs : s i = s j) :
    s ∘ Equiv.swap i j = s := by
  funext k
  by_cases hi : k = i
  · simp [hi, hs]
  by_cases hj : k = j
  · simp [hj, hs]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem equal_bars (hstat : Statistics l F) (hne : i ≠ j) (hz : PairZero l F i j)
    (s : Pattern (n+1)) (hs : s i = s j) :
    difference i j ^ (l+2) ∣ F s := by
  have hv : Vanish i j (l+1) (F s) := by simpa only [if_pos hs] using hz s
  apply parity_restore i j hne (l+3) (by omega) (F s) ((vanish_iff i j hne _ _).mp hv)
  rw [hstat i j hne, swap_fixed hs, show l + 3 + 1 = l + 4 by omega, pow_add]
  norm_num

theorem pair_factor (hstat : Statistics l F) (hne : i ≠ j) (hz : PairZero l F i j)
    (s : Pattern (n+1)) : difference i j ^ (l+1) ∣ F s := by
  by_cases hs : s i = s j
  · exact dvd_trans (pow_dvd_pow _ (by omega : l + 1 ≤ l + 2))
      (equal_bars hstat hne hz s hs)
  have h := hz s
  rw [if_neg hs, vanish_iff i j hne, vanish_iff i j hne] at h
  have ht : (s ∘ Equiv.swap i j) ∘ Equiv.swap i j = s := by funext k; simp
  have hd : difference i j ^ (l+1) ∣ (F s - F (s ∘ Equiv.swap i j)) := by
    apply parity_restore i j hne (l+2) (by omega) _ h.2
    rw [map_sub, hstat i j hne, hstat i j hne, ht, show l + 2 + 1 = l + 3 by omega, pow_add]
    ring
  have h2 := dvd_add h.1 hd
  rw [show F s + F (s ∘ Equiv.swap i j) + (F s - F (s ∘ Equiv.swap i j)) = 2 * F s by ring] at h2
  have he : 2 * F s * half = F s := by
    rw [mul_right_comm, twice_half, one_mul]
  exact he ▸ dvd_mul_of_dvd_left h2 half

end
end FQHEResearch.StaticD03.Plane