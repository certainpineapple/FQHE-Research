import FQHEResearch.LaughlinE03Sylvester
import Mathlib.Algebra.Polynomial.RingDivision

/-! The high-orbital functional is the leading coefficient of a remainder.
It uses only monic division, hence commutes with scalar extension. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
variable {d s : ℕ} {U Z : Polynomial R}

theorem Full.monic (h : Full d U) : U.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ h.deg h.lead

theorem Full.square (h : Full d U) : Full (2*d) (U*U) := by
  rw [two_mul]
  exact ⟨natDegree_mul_le.trans (Nat.add_le_add h.deg h.deg),
    by rw [coeff_mul_add_eq_of_natDegree_le h.deg h.deg, h.lead, one_mul]⟩

theorem Full.map {S : Type*} [CommRing S] (h : Full d U) (φ : R →+* S) :
    Full d (U.map φ) :=
  ⟨natDegree_map_le.trans h.deg, by rw [coeff_map, h.lead, map_one]⟩

def high (d : ℕ) (U : Polynomial R) : Polynomial R →ₗ[R] R :=
  (lcoeff R d).comp (modByMonicHom (X * U))

theorem high_apply (d : ℕ) (U p : Polynomial R) :
    high d U p = (p %ₘ (X*U)).coeff d := rfl

theorem high_map {S : Type*} [CommRing S] (h : Full d U) (φ : R →+* S) (p : Polynomial R) :
    high d (U.map φ) (p.map φ) = φ (high d U p) := by
  rw [high_apply, high_apply, ← coeff_map, map_modByMonic φ (monic_X.mul h.monic),
    Polynomial.map_mul, map_X]

variable [Nontrivial R]

theorem Full.degree_eq (h : Full d U) : U.natDegree = d :=
  natDegree_eq_of_le_of_coeff_ne_zero h.deg (by rw [h.lead]; exact one_ne_zero)

theorem high_small (h : Full d U) (p : Polynomial R) (hp : p.natDegree ≤ d) :
    high d U p = p.coeff d := by
  rw [high_apply, (modByMonic_eq_self_iff (monic_X.mul h.monic)).mpr]
  apply degree_lt_degree
  rw [natDegree_X_mul h.monic.ne_zero, h.degree_eq]
  omega

theorem high_zero (h : Full d U) (p : Polynomial R) (hp : p.natDegree < d) :
    high d U p = 0 := by rw [high_small h p hp.le, coeff_eq_zero_of_natDegree_lt hp]

theorem high_mul (h : Full d U) (p : Polynomial R) :
    high d U (U * p) = p.coeff 0 := by
  have hdiv : X * U ∣ U * p - U * C (p.coeff 0) := by
    rw [← mul_sub, mul_comm X]
    exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by simp))
  rw [high_apply, modByMonic_eq_of_dvd_sub (monic_X.mul h.monic) hdiv, ← high_apply,
    high_small h _ (natDegree_mul_C_le _ _ |>.trans h.deg), coeff_mul_C, h.lead, one_mul]

theorem high_factor {b m : ℕ} {B : Polynomial R} (h : Full d U) (hb : Full b B)
    (hd : d = m+b) (he : U = X^m * B) (p : Polynomial R) :
    high d U (B * p) = p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, coeff_add, hp, hq]
  | monomial i c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comm B, mul_assoc, ← smul_eq_C_mul,
      map_smul, smul_eq_mul, coeff_C_mul]
    by_cases hi : i < m
    · rw [high_zero h _ ((deg_shift _ hb.deg).trans_lt (by omega)),
        coeff_X_pow, if_neg (by omega)]
    · rw [show X^i * B = U * X^(i-m) by
        rw [he, mul_right_comm (X^m) B, ← pow_add, Nat.add_sub_of_le (by omega)],
        high_mul h, coeff_X_pow, coeff_X_pow]
      split_ifs <;> first | rfl | omega

end FQHEResearch.LaughlinE03