import FQHEResearch.ChargedF04Support

/-! Paper IV, P.18. Strictness on the original flux sector, including
an odd number of holes. No size threshold is needed for either count. -/

namespace FQHEResearch.ParticleSupport
open ManyHoles

variable {s h p : ℕ}

theorem min_pos (s h : ℕ) : 0 < minCount s h :=
  Nat.choose_pos (by unfold mu; omega)

theorem min_lt_cf (s : ℕ) (hh : 1 ≤ h) : minCount s h < cfCount s h := by
  cases h with
  | zero => omega
  | succ h =>
    let a := mu s (h+1) + 3
    have ha : h ≤ a := by unfold a mu; omega
    have hb : a+1 ≤ N s (h+1) + (h+1) := by unfold a mu N q; omega
    have hlt : a.choose (h+1) < (a+1).choose (h+1) := by
      rw [Nat.choose_succ_succ]
      exact Nat.lt_add_of_pos_left (Nat.choose_pos ha)
    exact hlt.trans_le (Nat.choose_le_choose _ hb)

theorem min_ne_bot (s h : ℕ) (hp : 1 ≤ p) : Cmin s h p ≠ ⊥ := by
  intro hz
  have he := Cmin_finrank s h p hp
  rw [hz,finrank_bot] at he
  exact (min_pos s h).ne he

theorem min_lt_image (s : ℕ) (hh : 1 ≤ h) (hp : 1 ≤ p) :
    Cmin s h p < CF s h p := by
  refine lt_of_le_of_ne (Cmin_le_CF _ _ _) ?_
  intro he
  have hd := Cmin_finrank s h p hp
  rw [he,CF_finrank s h p hp] at hd
  exact (min_lt_cf s hh).ne hd.symm

/-- Strict gap in the counting formula from the r = 1 summand. -/
theorem cf_lt_count (hs : 1 ≤ s) (hh : 1 ≤ h) : cfCount s h < count s h := by
  have he : 0 < term s h 1 := by
    apply Nat.mul_pos
    · exact Nat.choose_pos (by omega)
    · exact Nat.choose_pos (by unfold N q; omega)
  have hsub : ({0,1} : Finset ℕ) ⊆ Finset.range (h+1) := by
    intro i hi
    simp at hi ⊢
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => Nat.zero_le (term s h i))
  simp only [Finset.sum_insert (by decide : 0 ∉ ({1} : Finset ℕ)),Finset.sum_singleton,
    term_zero] at hle
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right he) hle

theorem cutoff_particles (s h p : ℕ) :
    cutoff s p = (N s h - h - 4) / (2*(p+1)) := by
  rw [particles,show 2*s+h+4-h-4=2*s by omega,← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rfl

end FQHEResearch.ParticleSupport
