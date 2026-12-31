import FQHEResearch.ChargedF05Image
import FQHEResearch.ChargedF05Mixed

/-! Factor the center powers out of the physical determinant. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows

variable {k n p : ℕ}

theorem bridge_const (p : ℕ) (z : ℂ) (H L : V (n+1)) :
    bridge p 1 0 (C z * H) L = C z * bridge p 1 0 H L := by
  simp only [bridge,chargedPowerComponentBridgeLinear,LinearMap.coe_mk,AddHom.coe_mk,
    chargedYCopy,map_mul,rename_C]
  rw [mul_left_comm _ (C z),chargedPowerResidueRows_C_mul,map_mul,rename_C]

theorem bridge_raw (p : ℕ) (W N : Uni) (H : V (n+1)) :
    bridge p W N (chargedVandermonde^p) (chargedVandermonde * H) =
      raw p W N H := by
  rw [raw_formula]
  simp only [bridge,chargedPowerComponentBridgeLinear,LinearMap.coe_mk,AddHom.coe_mk,
    chargedYCopy,map_pow,chargedPowerResidueInput]
  rfl

theorem wall_eq (n : ℕ) (q : Chart k 0) :
    (∏ i : Fin (n+1), chargedLiftRow i (W q)) = wall (n+1) q := by
  simp only [lift_W,wall,Fintype.prod_prod_type,factor]

theorem clear_read (hp : 1 ≤ p) (q : Chart k 0) (hk : 1 ≤ k) (hu : k ≤ 2)
    (F : V (n+1)) :
    bridge p 1 0 (wall (n+1) q ^ (2*p) * chargedVandermonde^p)
      (wall (n+1) q * (chargedVandermonde*F)) =
      wall (n+1) q ^ (2*p) * raw p (W q) (N q p) F := by
  have he : chargedPowerWCross p (W q) = wall (n+1) q ^ (2*p) := by
    rw [chargedPowerWCross,Finset.prod_pow,wall_eq]
  rw [← he,← wall_eq,bridge_cross hp,N_root _ _ hk hu,bridge_raw]

theorem wall_one (q : Chart 1 0) : wall n q = pinned n (q.w 0) := by
  rw [wall,Fintype.prod_prod_type]
  simp [factor,pinned]

theorem wall_two (q : Chart 2 0) :
    wall n q = pinned n (q.w 0) * pinned n (q.w 1) := by
  rw [wall,Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two,factor,pinned,Finset.prod_mul_distrib]

theorem pinOne_delta (q : Chart 1 0) :
    pinOne q chargedVandermonde = wall n q * chargedVandermonde := by
  rw [pinOne,pin,chargedResidueHeadSpecialize_delta,wall_one]
  rfl

theorem pinTwo_delta (q : Chart 2 0) :
    pinTwo q chargedVandermonde =
      C (q.w 1 - q.w 0) * (wall (n+1) q * chargedVandermonde) := by
  rw [pinTwo,RingHom.comp_apply,two_delta,wall_two]

theorem scalar_ne (hp : 1 ≤ p) : chargedPowerPairScalar p 1 ≠ 0 := by
  have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [chargedPowerPairScalar,this,Nat.factorial_ne_zero]

end FQHEResearch.OrbitalWindow.Mark
