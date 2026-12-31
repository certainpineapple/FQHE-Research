import FQHEResearch.StaticD04OrthonormalRotate

/-! A single-coordinate occupation bound in the exact Fischer norm.
Unlike the total-degree Euler bound, this is uniform in spectator
degree when the relative coordinate has bounded occupation. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04 InnerProductSpace ComplexConjugate
noncomputable section

variable {s : ℕ}

theorem derivative_slot_mass (j : Fin s) (f : P s) :
    ‖pderiv j f‖^2 = ∑ m ∈ f.support, (m j : ℝ) * mass m * ‖coeff m f‖^2 := by
  have hs : (X j * pderiv j f).support ⊆ f.support := by
    intro m hm
    apply mem_support_iff.mpr
    have h := mem_support_iff.mp hm
    rw [number_coeff] at h
    exact right_ne_zero_of_mul h
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),← inner_X,inner_eq,pairing_on hs]
  change (∑ m ∈ f.support, (mass m : ℂ) * conj (coeff m (X j * pderiv j f)) * coeff m f).re = _
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [number_coeff]
  have he : (mass m : ℂ) * conj ((m j : ℂ) * coeff m f) * coeff m f =
      (((m j : ℝ) * mass m * ‖coeff m f‖^2 : ℝ) : ℂ) := by
    rw [map_mul,map_natCast]
    calc
      _ = (m j : ℂ) * (mass m : ℂ) * (coeff m f * conj (coeff m f)) := by ring
      _ = _ := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
        push_cast
        ring
  rw [he,Complex.ofReal_re]

theorem derivative_slot_bound (j : Fin s) (L : ℕ) (f : P s)
    (h : ∀ m ∈ f.support, m j ≤ L) :
    ‖pderiv j f‖^2 ≤ (L : ℝ) * ‖f‖^2 := by
  rw [derivative_slot_mass,norm_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hcast : (m j : ℝ) ≤ L := by exact_mod_cast h m hm
  calc
    _ = (m j : ℝ) * (mass m * ‖coeff m f‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcast
      (mul_nonneg (mass_pos m).le (sq_nonneg _))

end
end FQHEResearch.StaticD04
