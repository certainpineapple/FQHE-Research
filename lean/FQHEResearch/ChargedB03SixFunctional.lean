import FQHEResearch.ChargedB03SixTransfer
import FQHEResearch.ChargedB03Upper

/-! Specialization of B.21 to a vanished third-pair coefficient.
A and B below are the coefficients of v² and v(x+y) when the
first pair sits at zero, hence A=A_paper+B_paper/4, B=−B_paper/2. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02PhysicalDelta JainA01LocalRieszDirection
open JainPhysicalCalibration

noncomputable def test (p : ℕ) (F : P 5) : ℂ :=
  ∑ t : Bool × Bool, ellWeight p t * coeff (label16 p t.1 t.2) F

theorem test_eq (m : ℕ) (F : P 5) :
    let p := (m:ℂ)+1
    test (m+1) F = -4*(p-1)^2*(2*p+1)*read m F 0 0 +
      (9*p^3+43*p^2+19*p+1)*read m F 0 1 + (3*p+1)^2*read m F 1 1 := by
  simp [test,Fintype.sum_prod_type,Fintype.sum_bool,ellWeight,label_eq,bit,read]
  ring

theorem test_zero (m : ℕ) {F : P 5} (hf : Ordered 0 1 F) (A B : ℂ)
    (hd : read 0 F 0 0 = B/2) (he : read 0 F 0 1 = A-B)
    (hu : read 0 F 1 0 = -3*B) (hv : read 0 F 1 1 = 6*B-2*A)
    (hz : test (m+1) (Delta 5 ^ m * F) = 0) :
    A + (gamma (m+1):ℂ)*(A+B) = 0 := by
  obtain ⟨_,h0,h1,_,h3⟩ := transfer hf m
  rw [test_eq,h0,h1,h3,hd,he,hu,hv] at hz
  have hn : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
  have hc : 3*((m:ℂ)+1)+1 ≠ 0 := by
    exact_mod_cast (show 3*(m+1)+1 ≠ 0 by omega)
  unfold gamma
  push_cast
  field_simp
  apply mul_left_cancel₀ (show (4:ℂ)*((m:ℂ)+1) ≠ 0 from mul_ne_zero (by norm_num) hn)
  linear_combination hz

end FQHEResearch.SingleHole.Six
