import FQHEResearch.StaticD05ActualContactWeighted

/-! Zero actual contact forces every active physical row to vanish.
This is a strict consequence of the exact positive physical weights,
including the p=1 inactive anti row. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

theorem actual_row_weight_pos {p : ℕ} (hp : p=1 ∨ p=2) (k : Fin 4)
    (hk : k≠3 ∨ p=2) : 0<actualRowWeight p k := by
  rcases hp with rfl|rfl
  · fin_cases k <;> norm_num [actualRowWeight] at hk ⊢
    all_goals exact hk (by decide)
  · fin_cases k <;> norm_num [actualRowWeight]

theorem zero_contact_active_row {p : ℕ} (hp : p=1 ∨ p=2)
    {i j : Fin s} (hne : i≠j) {F : Wave s} (hz : contact i j p F=0)
    (b : Pattern s) (hi : b i=false) (hj : b j=false) (k : Fin 4)
    (hk : k≠3 ∨ p=2) : actualPairRow p i j F b k=0 := by
  rw [contact_weighted_mass hp hne,Four.mass] at hz
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => sq_nonneg ‖weightedPairRow p i j F a‖)).mp hz
      (b,k) (Finset.mem_univ _)
  rw [weighted_pair_row_norm_sq,if_pos ⟨hi,hj⟩] at h
  have hw : 0<planeWeight p/2*actualRowWeight p k :=
    mul_pos (div_pos (planeWeight_pos p) (by norm_num)) (actual_row_weight_pos hp k hk)
  have he := (mul_eq_zero.mp h).resolve_left hw.ne'
  apply norm_eq_zero.mp
  exact pow_eq_zero he

end
end FQHEResearch.StaticD05
