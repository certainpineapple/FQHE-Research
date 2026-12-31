import FQHEResearch.StaticD05PairAxisImage
import FQHEResearch.StaticD04SlotWindowTail
import FQHEResearch.StaticD05Jets

/-! Pull the finite relative-occupation window back to the actual
particle-coordinate guiding polynomial. The original D.2 contact
is unchanged, including all cyclotron-pattern derivative terms. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

def physicalPairWindow (i j : Fin s) (L : ℕ) (f : P s) : P s :=
  pairChartInv i j (slotWindow j L (pairChart i j f))

theorem physical_pair_window_tail {i j : Fin s} (hne : i ≠ j) (L : ℕ) (f : P s) :
    (X j-X i)^(L+1) ∣ f-physicalPairWindow i j L f := by
  have h := map_dvd (pairChartInv i j) (slot_window_tail_dvd j L (pairChart i j f))
  rw [map_pow,map_sub,pair_chart_left_inverse hne,pair_chart_inv_Xj hne,mul_pow] at h
  exact (dvd_mul_left _ _).trans h

theorem physical_pair_window_contact {i j : Fin s} (hne : i ≠ j)
    (p : ℕ) (F : Wave s) :
    contact i j p F = contact i j p (fun b => physicalPairWindow i j (p+2) (F b)) := by
  apply contact_congr hne
  intro b
  exact physical_pair_window_tail hne (p+2) (F b)

theorem physical_pair_window_norm {i j : Fin s} (hne : i ≠ j) (L : ℕ) (f : P s) :
    ‖physicalPairWindow i j L f‖ = ‖slotWindow j L (pairChart i j f)‖ := by
  have h := fischer_norm_orthRotate (pairFrame i j) (pair_frame_orthonormal hne)
    (physicalPairWindow i j L f)
  change ‖pairChart i j (physicalPairWindow i j L f)‖ = _ at h
  rw [physicalPairWindow,pair_chart_right_inverse hne] at h
  exact h.symm

theorem physical_pair_window_contractive {i j : Fin s} (hne : i ≠ j) (L : ℕ) (f : P s) :
    ‖physicalPairWindow i j L f‖ ≤ ‖f‖ := by
  rw [physical_pair_window_norm hne]
  exact (slot_window_norm _ _ _).trans_eq
    (fischer_norm_orthRotate (pairFrame i j) (pair_frame_orthonormal hne) f)

end
end FQHEResearch.StaticD05
