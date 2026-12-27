import FQHEResearch.LaughlinE01Rectangle

/-! Paper X, Appendix A. One-sided detection for all positive m. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin

variable {m s ℓ r : ℕ} {d : ℤ}

theorem window_width (r : ℕ) (hr : 0 < r) (q : Orb m s ℓ d) :
    ((ℓ-1 : ℕ) : ℤ) - ↑(r * (s-1)) ≤ (ℓ : ℤ) - 1 - (r : ℤ) * (s - 1 : ℤ) := by
  by_cases h : s = 0
  · simp [h]; omega
  · have := q.property.1 ⟨0, Nat.pos_of_ne_zero h⟩
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ s by omega), Nat.cast_one,
      Nat.cast_sub (show 1 ≤ ℓ by omega), Nat.cast_one]

private theorem odd_alternating (hm : m+1 = 2*r) (f : P s) (hs : Symmetric f) (d : ℤ)
    (σ : Perm (Fin s)) :
    rename σ (Δ s ^ m * grade d f) =
      ((Perm.sign σ : ℤ) : P s) * (Δ s ^ m * grade d f) := by
  have he : ((Perm.sign σ : ℤ) : P s) ^ m = ((Perm.sign σ : ℤ) : P s) := by
    have hn : 0 < r := by omega
    rw [show m = 2*(r-1)+1 by omega, pow_succ, pow_mul, ← Int.cast_pow,
      ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one, one_pow, one_mul]
  rw [map_mul, map_pow, rename_delta, mul_pow, he, grade_rename, hs, mul_assoc]

/-- Combining columns does not change the criterion. Vanishing of
one sorted sample per partition forces every labelled coefficient to vanish. -/
theorem window_detection (hm : 0 < m) (f : P s) (hs : Symmetric f)
    (hz : ∀ q : Rect s (width m s ℓ) d, sample ((m+1)/2) q f = 0)
    (q : Orb m s ℓ d) : coeff (idx q.val) (Δ s ^ m * f) = 0 := by
  let r := (m+1)/2
  let L := ℓ-1
  have hr : 0 < r := by dsimp [r]; omega
  have hw : (L : ℤ) - ↑(r * (s-1)) ≤ width m s ℓ := window_width r hr q
  have ht (z : Rect s ((L : ℤ) - ↑(r * (s-1))) d) : sample r z f = 0 :=
    hz ⟨z.val, z.property.1.trans hw, z.property.2.1,
      fun i => (z.property.2.2.1 i).trans hw, z.property.2.2.2⟩
  have hev := vanish_even hr L d f hs ht
  have hv (p : P s) : top L (Δ s ^ m * grade d f * p) = 0 := by
    rcases (show m = 2*r ∨ m+1 = 2*r by dsimp [r]; omega) with h|h
    · rw [h]; exact hev p
    · apply detect_odd L _ (odd_alternating h f hs d) _ p
      intro g
      rw [← mul_assoc (Δ s), ← pow_succ', h]
      exact hev g
  have he := hv (mono (flip L q.val))
  have hg : (Δ s ^ m).IsHomogeneous (root m s) := by
    rw [root, mul_comm]; exact (delta_grade s).pow _
  rw [top_read _ _ _ (by intro i; have := q.property.1 i; dsimp [L]; omega), grade_mul _ _ hg,
    grade_coeff, size_degree, if_pos (show size q.val = _ from q.property.2)] at he
  exact he

end FQHEResearch.Laughlin
