import FQHEResearch.StaticD04SlotDerivative
import FQHEResearch.StaticD04SlotOrthoSum
import FQHEResearch.StaticD05PairCenterChart

/-! Orthogonal selector for one relative occupation. The derivative norm
on a fixed occupation is exact, not the degree-window majorant. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

def slotBand (j : Fin s) (r : ℕ) (f : P s) : P s :=
  Finsupp.filter (fun m : Index s => m j = r) f

theorem slot_band_coeff (j : Fin s) (r : ℕ) (f : P s) (m : Index s) :
    coeff m (slotBand j r f) = if m j = r then coeff m f else 0 := rfl

theorem slot_band_grade (j : Fin s) (r : ℕ) (f : P s) :
    SlotGrade j r (slotBand j r f) := by
  intro m hm
  have h := mem_support_iff.mp hm
  rw [slot_band_coeff] at h
  by_contra hn
  exact h (if_neg hn)

theorem slot_band_derivative (j : Fin s) (r : ℕ) (f : P s) :
    slotBand j r (pderiv j f) = pderiv j (slotBand j (r+1) f) := by
  ext m
  rw [slot_band_coeff,derivative_coeff,derivative_coeff,slot_band_coeff]
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.add_right_cancel_iff]
  split_ifs <;> simp_all

theorem slot_grade_derivative_norm (j : Fin s) (r : ℕ) (f : P s)
    (h : SlotGrade j r f) : ‖pderiv j f‖^2 = (r:ℝ)*‖f‖^2 := by
  rw [derivative_slot_mass,norm_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm=>?_
  rw [h m hm]
  ring

theorem slot_band_derivative_norm (j : Fin s) (r : ℕ) (f : P s) :
    ‖slotBand j r (pderiv j f)‖^2=(r+1:ℕ)*‖slotBand j (r+1) f‖^2 := by
  rw [slot_band_derivative,slot_grade_derivative_norm j _ _ (slot_band_grade j _ _)]

theorem zero_slot_eq_band (j : Fin s) (f : P s) : zeroSlot j f=slotBand j 0 f := by
  rw [zero_slot_eq_window]
  ext m
  rw [slot_window_coeff,slot_band_coeff]
  simp

theorem slot_band_window_sum (j : Fin s) (L : ℕ) (f : P s) :
    slotWindow j L f = ∑ r∈Finset.range (L+1),slotBand j r f := by
  classical
  ext m
  rw [slot_window_coeff,coeff_sum]
  by_cases h : m j ≤ L
  · rw [if_pos h,Finset.sum_eq_single_of_mem (m j) (Finset.mem_range.mpr (by omega))]
    · simp [slot_band_coeff]
    · intro r hr hn
      rw [slot_band_coeff,if_neg (Ne.symm hn)]
  · rw [if_neg h]
    symm
    refine Finset.sum_eq_zero fun r hr=>?_
    rw [slot_band_coeff,if_neg (by intro he; have := Finset.mem_range.mp hr; omega)]

theorem slot_band_sum_norm (j : Fin s) (L : ℕ) (f : P s) :
    (∑ r∈Finset.range (L+1),‖slotBand j r f‖^2)=‖slotWindow j L f‖^2 := by
  rw [slot_band_window_sum,slot_grade_sum_norm_sq j _ _ (fun r _=>slot_band_grade j r f)]

end
end FQHEResearch.StaticD04
