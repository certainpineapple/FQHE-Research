import FQHEResearch.PairedH03Inner

/-! The parameter curve from the graph construction, with no
specialization or interpolation in t. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph
open JainA02RelativeIdeal

variable {N : ℕ} (w v x y : P N)

theorem local3_sum (z : P N) :
    local3 z w v x y + local3 z w v y x =
    channelA w v x y*((1+z)*C (1/2)) + channelB w v x y*(2*(1+z)) +
    channelC w v x y*(-2) := by
  rw [local3,local3,outer_flip w v x y,A_eq,B_eq,C_eq]
  have h := alternating w v x y
  linear_combination outer w v x y*(1+z)*(x-y)*h

theorem local4_sum (z : P N) :
    local4 z w v x y + local4 z w v y x =
      channelA w v x y*(z*(1+z)) +
      channelB w v x y*(8*(1+z)^2+4*z*(1+z)) + channelC w v x y*0 := by
  have h : local4 z w v y x = local4 z w v x y := by
    rw [local4,local4,outer_flip]
    ring
  rw [h,local4,A_eq,B_eq,C_eq,alternating,slope_center,slope_center]
  linear_combination outer w v x y*z*(1+z)*(x-y)^2*(w-v)^2 * (half (N:=N))

theorem third_row (t : ℂ) :
    let z : P N := C (t/2-1)
    row t ((1+z)*C (1/2)) (2*(1+z)) (-2) = (0 : P N) := by
  have h : 4*(3*t-2)*((1+(t/2-1))*(1/2))+(2-t)*(2*(1+(t/2-1)))+t^2*(-2) = 0 := by ring
  simpa [map_ofNat,row] using congrArg (C (σ:=Fin (N+1))) h

theorem fourth_row (t : ℂ) :
    let z : P N := C (t/2-1)
    row t (z*(1+z)) (8*(1+z)^2+4*z*(1+z)) 0 = (0 : P N) := by
  let z := t/2-1
  have h : 4*(3*t-2)*(z*(1+z))+(2-t)*(8*(1+z)^2+4*z*(1+z)) = 0 := by unfold z; ring
  simpa [map_ofNat,row,z] using congrArg (C (σ:=Fin (N+1))) h

end FQHEResearch.PairedH03.Graph
