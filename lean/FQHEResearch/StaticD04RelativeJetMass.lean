import FQHEResearch.StaticD04SlotBandMass
import FQHEResearch.StaticD04AllOrderRelativeBound

/-! Exact relative contact-jet oscillator mass at every nonnegative
occupation. The binomial window bound is NOT used for this identity. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

def diffN (i j : Fin s) : ℕ → P s → P s
| 0,f => f
| n+1,f => diffN i j n (pairDiff i j f)

def derivN (j : Fin s) : ℕ → P s → P s
| 0,f => f
| n+1,f => derivN j n (pderiv j f)

theorem derivN_C_mul (j : Fin s) (n : ℕ) (c : ℂ) (f : P s) :
    derivN j n (C c*f)=C c*derivN j n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [derivN,derivN,pderiv_C_mul,ih]

theorem derivN_outer (j : Fin s) (n : ℕ) (f : P s) :
    derivN j (n+1) f=pderiv j (derivN j n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [derivN,ih]
    rfl

theorem pair_chart_diffN {i j : Fin s} (hne : i≠j) (n : ℕ) (f : P s) :
    pairChart i j (diffN i j n f)=C (((2*pairRoot:ℝ)^n):ℂ)*derivN j n (pairChart i j f) := by
  induction n generalizing f with
  | zero => simp [diffN,derivN]
  | succ n ih =>
    rw [diffN,ih,pair_chart_diff hne,derivN_C_mul,← mul_assoc,← map_mul,pow_succ,
      Complex.ofReal_mul,derivN]

theorem derivN_band_mass (j : Fin s) (n r : ℕ) (f : P s) :
    ‖slotBand j r (derivN j n f)‖^2 =
      ((r+n).factorial:ℝ)/(r.factorial:ℝ)*‖slotBand j (r+n) f‖^2 := by
  induction n generalizing r with
  | zero => simp [derivN,div_self (show (r.factorial:ℝ)≠0 by positivity)]
  | succ n ih =>
    rw [derivN_outer,slot_band_derivative_norm,ih]
    have h : r+1+n=r+(n+1) := by omega
    rw [h,Nat.factorial_succ r,Nat.cast_mul]
    push_cast
    have hf : (r.factorial:ℝ)≠0 := by positivity
    have hr : (r:ℝ)+1≠0 := by positivity
    field_simp <;> ring

theorem pair_read_diffN_mass {i j : Fin s} (hne : i≠j) (n : ℕ) (f : P s) :
    ‖pairCenterRead i j (diffN i j n f)‖^2 =
      (2:ℝ)^n*(n.factorial:ℝ)*‖slotBand j n (pairChart i j f)‖^2 := by
  rw [pairCenterRead,pair_chart_diffN hne,map_mul,zero_slot_C,zero_slot_eq_band,
    C_mul',norm_smul,mul_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    derivN_band_mass]
  have hc : (2*pairRoot:ℝ)^2=2 := by nlinarith [pair_root_sq]
  rw [← pow_mul,Nat.mul_comm n 2,pow_mul,sq_abs,hc]
  simp
  <;> ring

end
end FQHEResearch.StaticD05
