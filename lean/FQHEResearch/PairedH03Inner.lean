import FQHEResearch.PairedH03SixRows

/-! The two-variable determinant entering both internal channels. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph
open JainA02RelativeIdeal

variable {N : ℕ} (w v x y : P N)

def center (w v : P N) := C (1/2)*(w+v)

theorem half : (2:P N) * C (1/2) = 1 := by
  rw [show (2:P N) = C (2:ℂ) by rw [map_ofNat],← map_mul]
  norm_num

theorem twice : 2*center w v = w+v := by
  rw [center,← mul_assoc,half,one_mul]

theorem slope_center : slope w v x = 2*(x-center w v) := by
  rw [slope,mul_sub,twice]
  ring

theorem alternating :
    quad w v x * slope w v y - quad w v y * slope w v x =
      (x-y)*(2*(x-center w v)*(y-center w v) + C (1/2)*(w-v)^2) := by
  have h (A B : P N) (he : 2*A = 2*B) : A = B := by
    have hh := congrArg (fun Z : JainA02RelativeIdeal.P N => C (1/2)*Z) he
    dsimp only at hh
    rwa [← mul_assoc,← mul_assoc,mul_comm (C _) 2,half,one_mul,one_mul] at hh
  apply h
  conv_rhs =>
    rw [mul_left_comm,mul_add,← mul_assoc _ (C _) _,half,one_mul,
      show 2*(2*(x-center w v)*(y-center w v)) =
        2*(x-center w v)*(2*(y-center w v)) by ring,← slope_center,← slope_center]
  unfold quad slope
  ring

theorem outer_eq : common w v x y = outer w v x y := by
  simp only [common,outer,quad,mul_pow,mul_assoc]

theorem outer_flip : outer w v y x = outer w v x y := by
  unfold outer
  rw [mul_comm (quad w v y ^ 2)]

theorem A_eq : channelA w v x y = outer w v x y * ((x-y)^2 * (w-v)^2) := by
  rw [← outer_eq,channelA,common,show (y-x)^2=(x-y)^2 by ring,
    show (w-v)^8=(w-v)^6*(w-v)^2 from pow_add (w-v) 6 2]
  ac_rfl

theorem B_eq : channelB w v x y =
    outer w v x y * ((x-y)^2*(x-center w v)*(y-center w v)) := by
  rw [channelB,outer_eq,center]
  ac_rfl

theorem C_eq : channelC w v x y = outer w v x y * (quad w v x * quad w v y) := by
  rw [channelC,outer_eq,quad,quad]
  ac_rfl

end FQHEResearch.PairedH03.Graph
