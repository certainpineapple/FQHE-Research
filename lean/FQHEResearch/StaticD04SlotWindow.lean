import FQHEResearch.StaticD04OrthonormalRotate

/-! The coefficient projection onto the first L+1 occupations of a
single guiding coordinate. Holomorphic multiplication cannot bring
a discarded coefficient back into this window. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

def slotWindow (j : Fin s) (L : ℕ) (f : P s) : P s :=
  Finsupp.filter (fun m : Index s => m j ≤ L) f

theorem slot_window_coeff (j : Fin s) (L : ℕ) (f : P s) (m : Index s) :
    coeff m (slotWindow j L f) = if m j ≤ L then coeff m f else 0 := rfl

theorem slot_window_support (j : Fin s) (L : ℕ) (f : P s) :
    (slotWindow j L f).support = f.support.filter (fun m => m j ≤ L) := rfl

theorem slot_window_norm (j : Fin s) (L : ℕ) (f : P s) :
    ‖slotWindow j L f‖ ≤ ‖f‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_eq,norm_eq,slot_window_support]
  calc
    _ = ∑ m ∈ f.support.filter (fun m => m j ≤ L), mass m * ‖coeff m f‖^2 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [slot_window_coeff,if_pos (Finset.mem_filter.mp hm).2]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m _ _ =>
      mul_nonneg (mass_pos m).le (sq_nonneg _))

theorem slot_window_homogeneous {j : Fin s} {L d : ℕ} {f : P s}
    (hf : f.IsHomogeneous d) : (slotWindow j L f).IsHomogeneous d := by
  intro m hm
  rw [slot_window_coeff] at hm
  split_ifs at hm
  · exact hf hm
  · exact (hm rfl).elim

theorem slot_window_mul (j : Fin s) (L : ℕ) (f g : P s) :
    slotWindow j L (f*g) = slotWindow j L (f*slotWindow j L g) := by
  ext m
  rw [slot_window_coeff,slot_window_coeff]
  by_cases hm : m j ≤ L
  · rw [if_pos hm,if_pos hm,coeff_mul,coeff_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' := Finset.mem_antidiagonal.mp he
    have hj := congrArg (fun v : Index s => v j) he'
    simp only [Finsupp.add_apply] at hj
    rw [slot_window_coeff,if_pos (by omega : e.2 j ≤ L)]
  · rw [if_neg hm,if_neg hm]

end
end FQHEResearch.StaticD04
