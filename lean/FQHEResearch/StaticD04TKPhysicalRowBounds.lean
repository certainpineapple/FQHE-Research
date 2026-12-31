import FQHEResearch.StaticD04TKPhysicalRows

/-! Sharp row estimates on the exact occupation selectors. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

def tkBandMass (i j : Fin s) (r : ℕ) (f : P s) : ℝ :=
  ‖slotBand j r (pairChart i j f)‖^2

theorem tk_band_nonneg (i j : Fin s) (r : ℕ) (f : P s) :
    0≤tkBandMass i j r f := sq_nonneg _

theorem tk_read_mass {i j : Fin s} (hne : i≠j) (r : ℕ) (c : ℂ) (f : P s) :
    ‖c • relativeRead i j r f‖^2 =
      ‖c‖^2*((2:ℝ)^r*(r.factorial:ℝ))*tkBandMass i j r f := by
  rw [norm_smul,mul_pow,relativeRead,pair_read_diffN_mass hne,tkBandMass]
  ring

theorem tk_ground_bound {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) :
    ‖tkGroundRow i j F b‖^2≤9*(
      tkBandMass i j 1 (F (setPair i j b false false))+
      tkBandMass i j 2 (F (setPair i j b false true))+
      tkBandMass i j 2 (F (setPair i j b true false))+
      tkBandMass i j 3 (F (setPair i j b true true))) := by
  unfold tkGroundRow
  simp only [sub_eq_add_neg]
  apply sharp_ground_row
  · simpa using tk_read_mass hne 1 1 (F (setPair i j b false false))
  · rw [norm_neg,tk_read_mass hne]
    norm_num [show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast <;> rfl,Complex.norm_real,Real.norm_eq_abs]
  · rw [tk_read_mass hne]
    norm_num [show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast <;> rfl,Complex.norm_real,Real.norm_eq_abs]
  · rw [norm_neg,tk_read_mass hne]
    norm_num [show (1/4:ℂ)=((1/4:ℝ):ℂ) by push_cast <;> rfl,Complex.norm_real,Real.norm_eq_abs,Nat.factorial]

theorem tk_plus_bound {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) :
    ‖tkPlusRow i j F b‖^2≤2*(tkBandMass i j 1 (F (setPair i j b false true))+
      tkBandMass i j 1 (F (setPair i j b true false))) := by
  unfold tkPlusRow
  apply sharp_plus_row <;>
    rw [tk_read_mass hne,Complex.norm_real,Real.norm_eq_abs,sq_abs,pair_root_sq] <;> norm_num

theorem tk_double_mass {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) :
    ‖tkDoubleRow i j F b‖^2=tkBandMass i j 1 (F (setPair i j b true true)) := by
  unfold tkDoubleRow
  rw [tk_read_mass hne,Complex.norm_real,Real.norm_eq_abs,sq_abs,pair_root_sq]
  norm_num

theorem tk_anti_bound {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) :
    ‖tkAntiRow i j F b‖^2≤4*(tkBandMass i j 0 (F (setPair i j b false true))+
      tkBandMass i j 0 (F (setPair i j b true false))+
      tkBandMass i j 1 (F (setPair i j b true true))) := by
  unfold tkAntiRow
  simp only [sub_eq_add_neg]
  apply sharp_anti_row
  · simpa using tk_read_mass hne 0 1 (F (setPair i j b false true))
  · rw [norm_neg]
    simpa using tk_read_mass hne 0 1 (F (setPair i j b true false))
  · simpa using tk_read_mass hne 1 1 (F (setPair i j b true true))

end
end FQHEResearch.StaticD05
