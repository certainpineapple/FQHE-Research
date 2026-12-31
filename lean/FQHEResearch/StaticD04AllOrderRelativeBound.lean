import FQHEResearch.StaticD04AllOrderPacket
import FQHEResearch.StaticD05PairLowBounds
import Mathlib.Algebra.Polynomial.Derivative

/-! Relative Hasse rows are iterated relative derivatives divided
by factorial; center derivatives cancel in the physical rows.
This permits degree-uniform estimates on the actual pair-low window
even when the spectator occupation tends to infinity. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

theorem pairHasseJet_sub (i j : Fin s) (a : ℕ) (f g : P s) :
    pairHasseJet i j a (f-g)=pairHasseJet i j a f-pairHasseJet i j a g := by
  simp [pairHasseJet]

theorem pairHasseJet_zero (i j : Fin s) (f : P s) :
    pairHasseJet i j 0 f=f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [pairHasseJet,pairHasse]
  | add f g hf hg => rw [pairHasseJet_add,hf,hg]
  | mul_X f k hf =>
    unfold pairHasseJet at hf ⊢
    rw [map_mul,Polynomial.mul_coeff_zero,hf]
    simp only [pairHasse,eval₂Hom_X',pairHassePoint]
    split_ifs <;> simp

theorem pairHasse_derivative {i j : Fin s} (hne : i≠j) (f : P s) :
    Polynomial.derivative (pairHasse i j f)=pairHasse i j (pairDiff i j f) := by
  have hx (k : Fin s) :
      Polynomial.derivative (pairHasse i j (X k))=pairHasse i j (pairDiff i j (X k)) := by
    simp only [pairHasse,eval₂Hom_X',pairHassePoint,pair_diff_apply]
    split_ifs <;> simp_all [pderiv_X,Pi.single_apply]
  induction f using MvPolynomial.induction_on with
  | C c => simp [pairHasse,pairDiff]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f k ih =>
    have hd : pairDiff i j (f*X k)=pairDiff i j f*X k+f*pairDiff i j (X k) := by
      simp only [pair_diff_apply,pderiv_mul]
      ring
    rw [map_mul,Polynomial.derivative_mul,ih,hx,hd,map_add,map_mul,map_mul]

theorem pairHasseJet_succ_smul {i j : Fin s} (hne : i≠j) (a : ℕ) (f : P s) :
    (a.succ:ℂ) • pairHasseJet i j a.succ f =
      pairHasseJet i j a (pairDiff i j f) := by
  unfold pairHasseJet
  rw [← pairHasse_derivative hne,Polynomial.coeff_derivative,← C_mul']
  simp only [Nat.cast_succ, Nat.add_comm 1 a, map_add, map_one]
  simp only [Nat.succ_eq_add_one,Nat.add_comm 1 a,map_natCast]
  ring

theorem pairHasseJet_common {i j : Fin s} (hne : i≠j) (a : ℕ) (f : P s) :
    pairHasseJet i j a (pairCommon i j f)=pairCommon i j (pairHasseJet i j a f) := by
  induction a generalizing f with
  | zero => simp only [pairHasseJet_zero]
  | succ a ih =>
    have hc : (a.succ:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    apply smul_right_injective _ hc
    change (a.succ:ℂ) • pairHasseJet i j a.succ (pairCommon i j f) =
      (a.succ:ℂ) • pairCommon i j (pairHasseJet i j a.succ f)
    rw [pairHasseJet_succ_smul hne,← map_smul,pairHasseJet_succ_smul hne]
    have he : pairDiff i j (pairCommon i j f)=pairCommon i j (pairDiff i j f) := by
      simpa [pairJetDerive] using pair_derive_common (i:=i) (j:=j) 2 f
    rw [he,ih]

theorem allCenterPlus_relative {i j : Fin s} (hne : i≠j)
    (a : ℕ) (F : Wave s) (b : Pattern s) :
    allCenterPlus i j a F b=pairHasseJet i j a (pairPlus i j F b) := by
  unfold allCenterPlus allCenterDouble
  rw [← pairHasseJet_add,pair_bar_sum,pairHasseJet_sub,pairHasseJet_common hne]
  unfold pairDouble
  ring

theorem allCenterGround_relative {i j : Fin s} (hne : i≠j)
    (a : ℕ) (F : Wave s) (b : Pattern s) :
    allCenterGround i j a F b=pairHasseJet i j a (pairGround i j F b) := by
  unfold allCenterGround allCenterDouble
  rw [pair_center_constant,pairHasseJet_add,pairHasseJet_sub,pairHasseJet_scale,
    pairHasseJet_scale,pairHasseJet_common hne,pairHasseJet_common hne,
    pairHasseJet_common hne,allCenterPlus_relative hne]
  unfold pairDouble
  ring

theorem allCenterAnti_relative (i j : Fin s)
    (a : ℕ) (F : Wave s) (b : Pattern s) :
    allCenterAnti i j a F b=pairHasseJet i j a (pairAnti i j F b) := by
  rw [allCenterAnti,← pairHasseJet_sub,pair_bar_diff]

theorem pair_low_diff_norm_all {i j : Fin s} (hne : i≠j) {L : ℕ} {f : P s}
    (hf : PairLow i j L f) :
    ‖pairDiff i j f‖≤Real.sqrt (2*(L:ℝ))*‖f‖ := by
  have hnorm (g : P s) : ‖pairChart i j g‖=‖g‖ :=
    fischer_norm_orthRotate (pairFrame i j) (pair_frame_orthonormal hne) g
  have hd := derivative_slot_bound j L (pairChart i j f) hf
  have hc : ((2:ℝ)*pairRoot)^2=2 := by nlinarith [pair_root_sq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← hnorm (pairDiff i j f),pair_chart_diff hne,C_mul',norm_smul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,hc,mul_pow,Real.sq_sqrt (by positivity)]
  rw [hnorm] at hd
  nlinarith

theorem pair_low_hasse_norm {i j : Fin s} (hne : i≠j) {L : ℕ} (a : ℕ)
    {f : P s} (hf : PairLow i j L f) :
    ‖pairHasseJet i j a f‖≤(Real.sqrt (2*(L:ℝ)))^a*‖f‖ := by
  induction a generalizing f with
  | zero => simp [pairHasseJet_zero]
  | succ a ih =>
    have H := congrArg norm (pairHasseJet_succ_smul hne a f)
    rw [norm_smul,Complex.norm_natCast] at H
    have hc : (1:ℝ)≤(a.succ:ℝ) := by exact_mod_cast Nat.succ_pos a
    have h₁ : ‖pairHasseJet i j a.succ f‖≤‖pairHasseJet i j a (pairDiff i j f)‖ := by
      rw [← H]
      simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg (pairHasseJet i j a.succ f))
    refine h₁.trans ((ih (hf.diff hne)).trans ?_)
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (pair_low_diff_norm_all hne hf) (by positivity)

end
end FQHEResearch.StaticD05
