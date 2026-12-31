import FQHEResearch.StaticD05PairChartCommon
import FQHEResearch.StaticD05PairChartDerivative

/-! Low relative coordinate occupation is stable under the operators
in the actual four contact rows. Every estimate is independent of
total guiding degree. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

def PairLow (i j : Fin s) (L : ℕ) (f : P s) : Prop :=
  ∀ m ∈ (pairChart i j f).support, m j ≤ L

theorem pair_low_window (i j : Fin s) (hne : i ≠ j) (L : ℕ) (f : P s) :
    PairLow i j L (physicalPairWindow i j L f) := by
  intro m hm
  rw [physicalPairWindow,pair_chart_right_inverse hne,slot_window_support,Finset.mem_filter] at hm
  exact hm.2

theorem PairLow.add {i j : Fin s} {L : ℕ} {f g : P s}
    (hf : PairLow i j L f) (hg : PairLow i j L g) :
    PairLow i j L (f+g) := by
  intro m hm
  by_contra! hh
  have he := mem_support_iff.mp hm
  have h₁ : coeff m (pairChart i j f) = 0 := by
    by_contra h
    exact (not_le_of_gt hh) (hf m (mem_support_iff.mpr h))
  have h₂ : coeff m (pairChart i j g) = 0 := by
    by_contra h
    exact (not_le_of_gt hh) (hg m (mem_support_iff.mpr h))
  rw [map_add,coeff_add,h₁,h₂,add_zero] at he
  exact he rfl

theorem PairLow.sub {i j : Fin s} {L : ℕ} {f g : P s}
    (hf : PairLow i j L f) (hg : PairLow i j L g) :
    PairLow i j L (f-g) := by
  intro m hm
  by_contra! hh
  have he := mem_support_iff.mp hm
  have h₁ : coeff m (pairChart i j f) = 0 := by
    by_contra h
    exact (not_le_of_gt hh) (hf m (mem_support_iff.mpr h))
  have h₂ : coeff m (pairChart i j g) = 0 := by
    by_contra h
    exact (not_le_of_gt hh) (hg m (mem_support_iff.mpr h))
  rw [map_sub,coeff_sub,h₁,h₂,sub_zero] at he
  exact he rfl

theorem PairLow.scale {i j : Fin s} {L : ℕ} {f : P s}
    (hf : PairLow i j L f) (c : ℂ) : PairLow i j L (C c*f) := by
  intro m hm
  have he := mem_support_iff.mp hm
  rw [map_mul,show pairChart i j (C c)=C c from orthRotate_C _ _,coeff_C_mul] at he
  exact hf m (mem_support_iff.mpr (right_ne_zero_of_mul he))

theorem PairLow.diff {i j : Fin s} (hne : i ≠ j) {L : ℕ} {f : P s}
    (hf : PairLow i j L f) : PairLow i j L (pairDiff i j f) := by
  intro m hm
  have he := mem_support_iff.mp hm
  rw [pair_chart_diff hne,coeff_C_mul,derivative_coeff] at he
  have hs := hf (m+Finsupp.single j 1)
    (mem_support_iff.mpr (left_ne_zero_of_mul (right_ne_zero_of_mul he)))
  simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hs
  omega

theorem pair_low_diff_norm {i j : Fin s} (hne : i ≠ j) {L : ℕ} {f : P s}
    (hL : L ≤ 4) (hf : PairLow i j L f) :
    ‖pairDiff i j f‖ ≤ 4*‖f‖ := by
  have hnorm (g : P s) : ‖pairChart i j g‖ = ‖g‖ :=
    fischer_norm_orthRotate (pairFrame i j) (pair_frame_orthonormal hne) g
  have hd := derivative_slot_bound j L (pairChart i j f) hf
  have hc : ((2:ℝ)*pairRoot)^2 = 2 := by nlinarith [pair_root_sq]
  have hcast : (L:ℝ) ≤ 4 := by exact_mod_cast hL
  apply le_of_sq_le_sq _ (by positivity)
  rw [← hnorm (pairDiff i j f),pair_chart_diff hne,C_mul',norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,hc,mul_pow]
  have hd' : ‖pderiv j (pairChart i j f)‖^2 ≤ 4*‖f‖^2 :=
    hd.trans (by rw [hnorm]; gcongr)
  nlinarith

theorem pair_center_read_norm_le {i j : Fin s} (hne : i ≠ j) (f : P s) :
    ‖pairCenterRead i j f‖ ≤ ‖f‖ := by
  unfold pairCenterRead
  rw [zero_slot_eq_window]
  exact (slot_window_norm _ _ _).trans_eq
    (fischer_norm_orthRotate (pairFrame i j) (pair_frame_orthonormal hne) f)

end
end FQHEResearch.StaticD05
