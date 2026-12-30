import Mathlib.Tactic.Ring
import FQHEResearch.LaughlinE03High
import FQHEResearch.LaughlinE03Bezout

/-! The low-orbital functional and the common functional on all particles. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]

def low (m : ℕ) (G : Polynomial R) : Polynomial R →ₗ[R] R where
  toFun p := PowerSeries.coeff R m ((p : PowerSeries R) * PowerSeries.invOfUnit (G : PowerSeries R) 1)
  map_add' p q := by rw [coe_add, add_mul, map_add]
  map_smul' c p := by
    rw [smul_eq_C_mul, coe_mul, coe_C, mul_assoc, PowerSeries.coeff_C_mul,
      RingHom.id_apply, smul_eq_mul]

variable {G : Polynomial R} {m : ℕ}

theorem low_mul (h : G.coeff 0 = 1) (p : Polynomial R) : low m G (G * p) = p.coeff m := by
  simp only [low, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_comm G p, coe_mul, mul_assoc, PowerSeries.mul_invOfUnit _ _ h, mul_one, coeff_coe]

theorem low_zero (G : Polynomial R) {i : ℕ} (h : m < i) : low m G (X^i) = 0 := by
  simp only [low, LinearMap.coe_mk, AddHom.coe_mk]
  rw [coe_pow, coe_X, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

theorem low_map {S : Type*} [CommRing S] (h : G.coeff 0 = 1) (φ : R →+* S) (p : Polynomial R) :
    low m (G.map φ) (p.map φ) = φ (low m G p) := by
  have he : PowerSeries.invOfUnit (G.map φ) 1 =
      PowerSeries.map φ (PowerSeries.invOfUnit (G : PowerSeries R) 1) := by
    have h₁ := PowerSeries.invOfUnit_mul (G.map φ : PowerSeries S) 1 (by
      rw [constantCoeff_coe, coeff_map, h, map_one]; rfl)
    have h₂ := congrArg (PowerSeries.map φ) (PowerSeries.mul_invOfUnit (G : PowerSeries R) 1 h)
    rw [map_mul, map_one, ← polynomial_map_coe] at h₂
    exact left_inv_eq_right_inv h₁ h₂
  rw [polynomial_map_coe] at he
  simp only [low, LinearMap.coe_mk, AddHom.coe_mk, he, polynomial_map_coe,
    ← map_mul, PowerSeries.coeff_map]

theorem glue {d b : ℕ} {B U : Polynomial R} [Nontrivial R] (hu : Full d U)
    (hb : Full b B) (hg : G.coeff 0 = 1) (hd : d = m+b) (he : U = X^m * B)
    (hc : IsCoprime B G) :
    ∃ S : Polynomial R →ₗ[R] R, (∀ p, S (B*p) = low m G p) ∧
      (∀ p, S (G*p) = high d U p) := by
  obtain ⟨u,v,h⟩ := hc
  refine ⟨(low m G).comp (LinearMap.mulLeft R u) + (high d U).comp (LinearMap.mulLeft R v), ?_, ?_⟩
  · intro p
    change low m G (u * (B * p)) + high d U (v * (B * p)) = _
    rw [mul_left_comm v B, high_factor hu hb hd he, ← low_mul hg, ← map_add]
    congr 1
    conv_rhs => rw [← one_mul p, ← h]
    ring
  · intro p
    change low m G (u * (G * p)) + high d U (v * (G * p)) = _
    rw [mul_left_comm u G, low_mul hg, ← high_factor hu hb hd he, ← map_add]
    congr 1
    conv_rhs => rw [← one_mul p, ← h]
    ring

end FQHEResearch.LaughlinE03