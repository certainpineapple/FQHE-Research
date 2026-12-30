import FQHEResearch.StaticD03Carrier

/-! Taylor entries of a pair of bidegree (N+1,1) monomials.
The exponents r,s count powers from the common frame. -/

namespace FQHEResearch.StaticD03.Chart
open Filter Topology
noncomputable section

structure Powers where
  z : ℕ
  bar : ℕ

structure Product where
  left : Powers
  right : Powers

variable (u : Product) (k h r s : ℕ)

def exponent : Powers where
  z := u.left.z + u.right.z - (k-r) + s
  bar := u.left.bar + u.right.bar - (h-s) + r

def jet (t : ℝ) : ℝ :=
  carrier u.left.z u.right.z r t * signs u.left.z u.right.z (k-r) *
  (t^s * signs (1-u.right.bar) (1-u.left.bar) s) * signs u.left.bar u.right.bar (h-s)

def planeJet := signs u.left.z u.right.z k * signs u.left.bar u.right.bar h

theorem jet_cont : Continuous (jet u k h r s) :=
  (((carrier_cont _ _ _).mul continuous_const).mul
    ((continuous_id.pow _).mul continuous_const)).mul continuous_const

theorem jet_zero : jet u k h r s 0 = if r = 0 ∧ s = 0 then planeJet u k h else 0 := by
  by_cases hr : r = 0 <;> by_cases hs : s = 0 <;>
    simp [jet, planeJet, carrier_zero, signs_zero, hr, hs]

/-- The angular test and the radial area integral after removing
(1+|w|²/N)^(-2N-4) from the product of a pair with its conjugate. -/
def moment (u v : Powers) (t : ℝ) : ℝ :=
  if u.z + v.bar = u.bar + v.z then radial 2 5 (u.z + v.bar) t else 0

theorem moment_regular (u v : Powers) : ContinuousAt (moment u v) 0 := by
  unfold moment
  split_ifs
  · exact radial_regular (by decide) _ _
  · exact continuousAt_const

def gaussian (u v : Powers) :=
  if u.z + v.bar = u.bar + v.z then
    (Nat.factorial (u.z + v.bar) : ℝ) / 2^(u.z + v.bar + 1) else 0

theorem moment_zero (u v : Powers) : moment u v 0 = gaussian u v := by
  simp [moment, gaussian, radial_zero]

def overlap (u v : Product) (k h : ℕ) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k+1), ∑ s ∈ Finset.range (h+1),
    ∑ a ∈ Finset.range (k+1), ∑ b ∈ Finset.range (h+1),
      jet u k h r s t * jet v k h a b t *
      moment (exponent u k h r s) (exponent v k h a b) t

theorem overlap_regular (u v : Product) (k h : ℕ) :
    ContinuousAt (overlap u v k h) 0 := by
  unfold ContinuousAt overlap
  refine tendsto_finset_sum _ fun r _ => tendsto_finset_sum _ fun s _ =>
    tendsto_finset_sum _ fun a _ => tendsto_finset_sum _ fun b _ => ?_
  exact ((jet_cont _ _ _ _ _).continuousAt.mul
    (jet_cont _ _ _ _ _).continuousAt).mul (moment_regular _ _)

theorem overlap_zero (u v : Product) (k h : ℕ) :
    overlap u v k h 0 = planeJet u k h * planeJet v k h *
      gaussian (exponent u k h 0 0) (exponent v k h 0 0) := by
  simp [overlap, jet_zero, moment_zero, ite_and, ite_mul, mul_ite]

end
end FQHEResearch.StaticD03.Chart