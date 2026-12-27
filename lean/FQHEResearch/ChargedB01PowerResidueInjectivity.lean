import FQHEResearch.ChargedB01PowerResidueOneBase
import FQHEResearch.ChargedResidueInjectivity

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- The actual cleared original residue map is injective under the
paper's pole/degree conditions. No physical assumptions in statement. -/
theorem chargedPowerResidueProjection_injective (power : ℕ) (hp₀ : 1≤power) (κ : ℂ) (hκ : κ≠0)
    (r n : ℕ) (S : Finset ℂ) (weights : ℂ→ℝ)
    (hp : ∀ w∈S,0<weights w) (hc : r+2≤S.card)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (hdeg : chargedResidueBound r R)
    (hzero : chargedPowerClearedResidueProjection power κ (chargedPowerC power) (chargedCenterProduct S)
      (chargedPoleNumerator S weights) R=0) : R=0 := by
  classical
  induction n generalizing S weights with
  | zero =>
    exact chargedPowerResidueProjection_one_injective power κ (chargedPowerC power) hκ S weights hp r hc R hdeg hzero
  | succ n ih =>
    letI : NoZeroDivisors (MvPolynomial (Fin (n+1)) ℂ) :=
      finiteMvPolynomial_noZeroDivisors ℂ (n+1)
    have hB : ∀ w∈S,∀ ε,chargedResidueHeadB R w ε=0 := by
      intro w hw ε
      let W0 := chargedCenterProduct (S.erase w)
      let N := chargedPoleNumerator S weights
      let weights' : ℂ→ℝ := fun z=>weights z+if z=w then ((power:ℝ)-((power:ℝ)-1)/2) else 0
      have hW : chargedCenterProduct S=(X-C w)*W0 := chargedCenterProduct_existing_factor S w hw
      have hN : chargedPoleNumerator S weights'=N+C ((power:ℂ)-chargedPowerC power)*W0 := by
        have hδ : Complex.ofReal ((power:ℝ)-((power:ℝ)-1)/2)=
            (power:ℂ)-chargedPowerC power := by
          simp only [chargedPowerC,Complex.ofReal_sub,Complex.ofReal_div,
            Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat]
        rw [← hδ]
        simpa only [weights',N,W0] using chargedPoleNumerator_shift_existing S weights w hw ((power:ℝ)-((power:ℝ)-1)/2)
      have hz := congrArg (chargedResidueHeadSpecialize (n+1) w) hzero
      rw [hW,chargedPowerResidueProjection_head_existing power hp₀ κ (chargedPowerC power) w W0 N R,map_zero] at hz
      have hfactor : (MvPolynomial.C (N.eval w)*
          ∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^(power+1))≠0 :=
        mul_ne_zero
          (MvPolynomial.C_ne_zero.mpr (chargedPoleNumerator_ne_zero_at_center S weights w hw (hp w hw)))
          (chargedResidue_cross_ne_zero (n+1) w (power+1))
      have htail : chargedPowerClearedResidueProjection power κ (chargedPowerC power) ((X-C w)*W0) (N+C ((power:ℂ)-chargedPowerC power)*W0)
          (chargedResidueHeadB R w)=0 := (mul_eq_zero.mp hz).resolve_left hfactor
      rw [←hW,←hN] at htail
      have hp' : ∀ z∈S,0<weights' z :=
        chargedPoleWeights_shift_existing S weights w ((power:ℝ)-((power:ℝ)-1)/2) hp (chargedPowerMarker_pos power hp₀).le
      have hred : chargedResidueHeadB R w=0 :=
        ih S weights' hp' hc (chargedResidueHeadB R w) (chargedResidueHeadB_bound r R hdeg w) htail
      exact congrFun hred ε
    have hrel := chargedResidue_headB_relation r S R hdeg hc hB
    have hF : ∀ w∉S,∀ ε,chargedResidueHeadF R w ε=0 := by
      intro w hw ε
      let W := chargedCenterProduct S
      let N := chargedPoleNumerator S weights
      let S' := insert w S
      let weights' : ℂ→ℝ := fun z=>if z=w then ((power:ℝ)-((power:ℝ)-1)/2) else weights z
      have hW : chargedCenterProduct S'=(X-C w)*W := chargedCenterProduct_insert S w hw
      have hN : chargedPoleNumerator S' weights'=(X-C w)*N+C ((power:ℂ)-chargedPowerC power)*W := by
        have hδ : Complex.ofReal ((power:ℝ)-((power:ℝ)-1)/2)=
            (power:ℂ)-chargedPowerC power := by
          simp only [chargedPowerC,Complex.ofReal_sub,Complex.ofReal_div,
            Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat]
        rw [← hδ]
        simpa only [S',weights',N,W] using chargedPoleNumerator_shift_fresh S weights w hw ((power:ℝ)-((power:ℝ)-1)/2)
      have hz := congrArg (chargedResidueHeadSpecialize (n+1) w) hzero
      rw [chargedPowerResidueProjection_head_fresh power hp₀ κ (chargedPowerC power) w W N R hrel,map_zero] at hz
      have hfactor : (MvPolynomial.C (κ*W.eval w)*
          ∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^power)≠0 :=
        mul_ne_zero
          (MvPolynomial.C_ne_zero.mpr (mul_ne_zero hκ (chargedCenterProduct_eval_ne_zero_off S w hw)))
          (chargedResidue_cross_ne_zero (n+1) w power)
      have htail : chargedPowerClearedResidueProjection power κ (chargedPowerC power) ((X-C w)*W) ((X-C w)*N+C ((power:ℂ)-chargedPowerC power)*W)
          (chargedResidueHeadF R w)=0 := (mul_eq_zero.mp hz).resolve_left hfactor
      rw [←hW,←hN] at htail
      have hp' : ∀ z∈S',0<weights' z :=
        chargedPoleWeights_shift_fresh S weights w ((power:ℝ)-((power:ℝ)-1)/2) hp (chargedPowerMarker_pos power hp₀)
      have hc' : r+2≤S'.card := by
        dsimp [S']
        simp [hw]
        omega
      have hred : chargedResidueHeadF R w=0 :=
        ih S' weights' hp' hc' (chargedResidueHeadF R w) (chargedResidueHeadF_bound r R hdeg w) htail
      exact congrFun hred ε
    exact chargedResidue_headF_finish S R hrel hF

end FQHEResearch
