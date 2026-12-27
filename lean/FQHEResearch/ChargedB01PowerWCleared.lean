import FQHEResearch.ChargedB01PowerCenters
import FQHEResearch.ChargedWClearedRow

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedPowerClearedRow {q : ℕ} (κ c : ℂ) (i : Fin (q+1))
    (W N F G : ℂ[X]) (H : MvPolynomial (Fin (q+1)) ℂ) :
    MvPolynomial (Fin (q+1)) ℂ :=
  let B := chargedPhysicalRowB F G
  chargedLiftRow i W*(MvPolynomial.C κ*chargedLiftRow i F-
      MvPolynomial.C c*chargedLiftRow i B.derivative)*H+
    chargedLiftRow i W*chargedLiftRow i B*chargedPartial i H+
      chargedLiftRow i N*chargedLiftRow i B*H

theorem chargedPowerRowA_mul (κ c : ℂ) (W F G : ℂ[X]) :
    chargedPowerRowA κ c (W*F) (W*G)=
      C κ*W*F-C c*(W*chargedPhysicalRowB F G).derivative := by
  have hb : W*G-X*(W*F)=W*(G-X*F) := by ring
  simp only [chargedPowerRowA,chargedPhysicalRowB,hb]
  ring

/-- Exact W^(2p) factorization of actual row action:
the cleared numerator has positive coefficient 2p−c. -/
theorem chargedPowerRowAt_W_quotient {q : ℕ} (p : ℕ) (hp : 1≤p)
    (κ c : ℂ) (i : Fin (q+1)) (W F G : ℂ[X])
    (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowAt i (chargedPowerRowA κ c (W*F) (W*G))
      (chargedPhysicalRowB (W*F) (W*G)) ((chargedLiftRow i W)^(2*p)*H) =
      (chargedLiftRow i W)^(2*p)*
        chargedPowerClearedRow κ c i W (C (2*(p:ℂ)-c)*W.derivative) F G H := by
  rw [chargedPowerRowA_mul,chargedPhysicalRowB_mul (κ:=κ)]
  simp only [chargedRowAt,chargedPowerClearedRow,Polynomial.derivative_mul,
    chargedLiftRow_add,chargedLiftRow_sub,chargedLiftRow_mul,chargedLiftRow_C,
    chargedPartial_mul,chargedB01Partial_pow,chargedPartial_lift_same,
    map_mul,map_sub,map_ofNat,map_natCast,Nat.cast_mul]
  -- Normalize powers to a successor exponent, making the same
  -- identity available to ring normalization without division by W.
  cases p with
  | zero => omega
  | succ p =>
    have hpow : 2*(p+1)=2*p+1+1 := by omega
    have hpred : 2*(p+1)-1=2*p+1 := by omega
    -- Rewrite the predecessor before expanding the parent power.
    simp only [hpred]
    simp only [hpow,pow_succ,Nat.cast_succ,Nat.cast_add,Nat.cast_mul]
    have hNat (n : ℕ) : chargedLiftRow i (n : ℂ[X]) =
        (n : MvPolynomial (Fin (q+1)) ℂ) := by
      simpa only [map_natCast] using chargedLiftRow_C i (n : ℂ)
    have hTwo : chargedLiftRow i (2 : ℂ[X]) =
        (2 : MvPolynomial (Fin (q+1)) ℂ) := by
      simpa only [map_ofNat] using chargedLiftRow_C i (2 : ℂ)
    have hOne : chargedLiftRow i (1 : ℂ[X]) =
        (1 : MvPolynomial (Fin (q+1)) ℂ) := by
      simpa only [map_one] using chargedLiftRow_C i (1 : ℂ)
    simp only [chargedLiftRow_add,hNat,hTwo,hOne]
    ring

theorem chargedPowerPartial_W_off {q : ℕ} (i : Fin (q+1))
    (p : ℕ) (W : ℂ[X]) (S : Finset (Fin (q+1))) (hi : i∉S) :
    chargedPartial i (∏ j∈S,(chargedLiftRow j W)^(2*p))=0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chargedPartial_C i 1
  | @insert j S hj ih =>
    have hne : j≠i := fun he=>hi (he ▸ Finset.mem_insert_self j S)
    have hi' : i∉S := fun he=>hi (Finset.mem_insert_of_mem he)
    rw [Finset.prod_insert hj,chargedPartial_mul,chargedB01Partial_pow,
      chargedPartial_lift_other i j hne,ih hi']
    ring

theorem chargedPowerRow_W_cross {q : ℕ} (p : ℕ) (hp : 1≤p) (κ c : ℂ) (i : Fin (q+1))
    (W F G : ℂ[X]) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowAt i (chargedPowerRowA κ c (W*F) (W*G)) (chargedPhysicalRowB (W*F) (W*G))
      (chargedPowerWCross p W*H) =
      chargedPowerWCross p W*
        chargedPowerClearedRow κ c i W (C (2*(p:ℂ)-c)*W.derivative) F G H := by
  classical
  let R : MvPolynomial (Fin (q+1)) ℂ :=
    ∏ j∈(Finset.univ : Finset (Fin (q+1))).erase i,(chargedLiftRow j W)^(2*p)
  have hR : chargedPartial i R=0 := chargedPowerPartial_W_off i p W _ (by simp)
  have he : chargedPowerWCross p W=(chargedLiftRow i W)^(2*p)*R := by
    unfold chargedPowerWCross
    exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [he,show (chargedLiftRow i W)^(2*p)*R*H = R*((chargedLiftRow i W)^(2*p)*H) by ring]
  rw [chargedRowAt_mul_independent i _ _ R _ hR,chargedPowerRowAt_W_quotient p hp κ c i]
  ring

end FQHEResearch
