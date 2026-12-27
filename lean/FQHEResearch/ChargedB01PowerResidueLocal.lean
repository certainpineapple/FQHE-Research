import FQHEResearch.ChargedB01PowerPairJets
import FQHEResearch.ChargedResidueLocalShift

namespace FQHEResearch
open MvPolynomial

noncomputable def chargedPowerClearedMixed {q : ℕ} (c : ℂ) (i j : Fin (q+1))
    (W N H : MvPolynomial (Fin (q+1)) ℂ) : MvPolynomial (Fin (q+1)) ℂ :=
  W*(-C c*chargedPartial i H+chargedPartial j H)+N*H

/-- General double-copy marker algebra. First copy gains one power,
second copy gains p powers, and the exact pole increment is p−c. -/
theorem chargedPowerMixed_cross_collapse {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (p : ℕ) (hp : 1≤p) (c w : ℂ) (W N H : MvPolynomial (Fin (q+1)) ℂ) :
    rename (chargedCollapse i j)
      (chargedPowerClearedMixed c i j W N ((X i-C w)*(X j-C w)^p*H)) =
      (X i-C w)^(p+1)*rename (chargedCollapse i j) (chargedPowerClearedMixed c i j W N H)+
      C ((p:ℂ)-c)*(X i-C w)^p*rename (chargedCollapse i j) W*
        rename (chargedCollapse i j) H := by
  classical
  simp only [chargedPowerClearedMixed,chargedPartial_mul,chargedB01Partial_pow,chargedPartial_sub_center,
    if_pos rfl,if_neg hne,if_neg (Ne.symm hne),zero_mul,mul_zero,zero_add,add_zero,
    one_mul,mul_one,map_add,map_mul,map_sub,map_neg,rename_X,rename_C,chargedCollapse,
    if_true,if_false,map_one,map_zero,map_pow,map_natCast]
  cases p with
  | zero => omega
  | succ p =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    ring

theorem chargedPowerMixed_cross_existing {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (p : ℕ) (hp : 1≤p) (c w : ℂ) (W0 N H : MvPolynomial (Fin (q+1)) ℂ) :
    rename (chargedCollapse i j) (chargedPowerClearedMixed c i j ((X i-C w)*W0) N
      ((X i-C w)*(X j-C w)^p*H)) =
      (X i-C w)^(p+1)*rename (chargedCollapse i j)
        (chargedPowerClearedMixed c i j ((X i-C w)*W0) (N+C ((p:ℂ)-c)*W0) H) := by
  rw [chargedPowerMixed_cross_collapse i j hne p hp c w]
  simp only [chargedPowerClearedMixed,map_add,map_mul,map_sub,map_neg,rename_X,rename_C,
    chargedCollapse,if_neg hne,if_pos rfl,map_pow,pow_succ]
  ring

theorem chargedPowerMixed_cross_fresh {q : ℕ} (i j : Fin (q+1)) (hne : i≠j)
    (p : ℕ) (hp : 1≤p) (c w : ℂ) (W N H : MvPolynomial (Fin (q+1)) ℂ) :
    rename (chargedCollapse i j) (chargedPowerClearedMixed c i j W N
      ((X i-C w)*(X j-C w)^p*H)) =
      (X i-C w)^p*rename (chargedCollapse i j)
        (chargedPowerClearedMixed c i j ((X i-C w)*W) ((X i-C w)*N+C ((p:ℂ)-c)*W) H) := by
  rw [chargedPowerMixed_cross_collapse i j hne p hp c w]
  simp only [chargedPowerClearedMixed,map_add,map_mul,map_sub,map_neg,rename_X,rename_C,
    chargedCollapse,if_neg hne,if_pos rfl,map_pow,pow_succ]
  ring

/-- Exact marker increments remain strictly positive even p=1. -/
theorem chargedPowerMarker_pos (p : ℕ) (hp : 1≤p) :
    0<(p:ℝ)-((p:ℝ)-1)/2 := by
  have hp' : (1:ℝ)≤(p:ℝ) := by exact_mod_cast hp
  linarith

theorem chargedPowerInitialPole_pos (p : ℕ) (hp : 1≤p) :
    0<2*(p:ℝ)-((p:ℝ)-1)/2 := by
  have hp' : (1:ℝ)≤(p:ℝ) := by exact_mod_cast hp
  linarith

end FQHEResearch
