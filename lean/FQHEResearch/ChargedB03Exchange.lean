import FQHEResearch.ChargedB03Occupancy

/-! The local, uncleared form of B.24. A split pair contributes
the opposite sign in the two Vandermonde denominators. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02CompactEq14 JainA02Eq15Product

variable {k s h : ℕ} {T : RPoly k s} {a : Fin s → Fin k} {i j : Fin k} {γ : ℝ}

/-- The order-three congruence needed from the six-particle test.
Only two assigned labels are specified. All other placements are free. -/
def Exchange (γ : ℝ) (T : RPoly k s) : Prop :=
  ∀ (a : Fin s → Fin k) (t : Fin s) (j : Fin k), a t ≠ j → 2 ≤ occ a (a t) →
    (X (a t) - X j)^3 ∣ place a T + C (γ : ℂ) * place (Function.update a t j) T

theorem reverse_dvd {P : Centers k} {r : ℕ}
    (hd : (X i - X j)^r ∣ P) : (X j - X i)^r ∣ P := by
  have he : (X j-X i : Centers k) ∣ X i-X j := by
    rw [← neg_sub (X j) (X i)]
    exact dvd_neg.mpr (dvd_refl _)
  exact (pow_dvd_pow_of_dvd he r).trans hd

theorem even_four {P : Centers k} (hij : i ≠ j) (hs : rename (Equiv.swap i j) P = P)
    (hd : (X i - X j)^3 ∣ P) : (X i - X j)^4 ∣ P := by
  obtain ⟨Q,hQ⟩ := hd
  let D : Centers k := (X i - X j)*Q
  have he : P = (X i - X j)^2 * D := by rw [hQ]; unfold D; ring
  have hsD : rename (Equiv.swap j i) D = D := by
    rw [he,map_mul,map_pow,map_sub,rename_X,rename_X,Equiv.swap_apply_left,
      Equiv.swap_apply_right,show (X j-X i : Centers k)^2 = (X i-X j)^2 by ring] at hs
    rw [Equiv.swap_comm]
    exact mul_left_cancel₀ (pow_ne_zero _ (generic_diff_prime j i hij.symm).ne_zero) hs
  have hdD : (X i - X j)^2 ∣ D :=
    generic_singleton_square j i hij.symm D (by simp [D,collapseAny,hij.symm]) hsD
  rw [he,show 4 = 2+2 by decide,pow_add]
  exact mul_dvd_mul (dvd_refl _) hdD

theorem Exchange.three (H : Exchange γ T) (hg : 1 < γ) (hij : i ≠ j)
    (hi : 2 ≤ occ a i) (hj : 1 ≤ occ a j) : (X i-X j)^3 ∣ place a T := by
  obtain ⟨t,ht⟩ := marked (show 0 < occ a i by omega)
  let b := Function.update a t j
  have hb : b t = j := Function.update_self _ _ _
  have hu : Function.update b t i = a := by simp [b,← ht]
  have hc : 2 ≤ occ b j := by
    change 2 ≤ occ (Function.update a t j) j
    rw [(occ_transfer ht hij).2]
    omega
  have ha := H a t j (by rw [ht]; exact hij) (by rw [ht]; exact hi)
  rw [ht] at ha
  have hB := H b t i (by rw [hb]; exact hij.symm) (by rw [hb]; exact hc)
  rw [hb,hu] at hB
  have h0 : (1:ℂ) - (γ:ℂ)^2 ≠ 0 := by
    have h : (1:ℝ) - γ^2 ≠ 0 := by nlinarith
    exact_mod_cast h
  have hd : (X i-X j)^3 ∣ C ((1:ℂ)-(γ:ℂ)^2) * place a T := by
    convert dvd_sub ha (dvd_mul_of_dvd_right (reverse_dvd hB) (C (γ:ℂ))) using 1
    simp only [map_sub,map_one,map_pow,b]
    ring
  have hf := dvd_mul_of_dvd_right hd (C (((1:ℂ)-(γ:ℂ)^2)⁻¹))
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ h0,map_one,one_mul] at hf

end FQHEResearch.SingleHole
