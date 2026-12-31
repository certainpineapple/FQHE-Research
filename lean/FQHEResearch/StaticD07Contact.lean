import FQHEResearch.StaticD03EnergyZero
import FQHEResearch.StaticD07Arithmetic

/-! Rational evaluation of the actual planar matrix entries of D03.
The polar Gaussian moment retains its angular selection rule. -/

namespace FQHEResearch.StaticD07.Q
open StaticD03.Chart

def signsQ (a c k : ℕ) : ℚ :=
  sumQ (fun j => (-1:ℚ)^j * Nat.fast_choose a j * Nat.fast_choose c (k-j)) (k+1)

def coeffQ (o : Orb) (side : Bool) : ℚ :=
  if o.1 then if side then -(o.2:ℚ) else 1 else if side then 0 else 1

def scaleQ (x : Pair) (i : Side) := coeffQ x.1 i.1 * coeffQ x.2 i.2

def jetQ (u : Product) (k h : ℕ) :=
  signsQ u.left.z u.right.z k * signsQ u.left.bar u.right.bar h

def momentQ (u v : Powers) : ℚ :=
  if u.z + v.bar = u.bar + v.z then
    (Nat.factorial (u.z + v.bar) : ℚ) / 2^(u.z + v.bar + 1) else 0

noncomputable section

def overlapQ (u v : Product) (k h : ℕ) : ℚ :=
  jetQ u k h * jetQ v k h * momentQ (exponent u k h 0 0) (exponent v k h 0 0)

def contactQ (p : ℕ) (x y : Pair) : ℚ :=
  2 * (Nat.factorial (p-1) : ℚ) / 2^(p-1) *
  ∑ i : Side, ∑ j : Side, scaleQ x i * scaleQ y j *
    ∑ o : StaticD01.Order p, overlapQ (monomial x i) (monomial y j) o.val.1.val o.val.2.val

theorem signs_cast (a c k : ℕ) : (signsQ a c k : ℝ) = signs a c k := by
  rw [signsQ, cast_sumQ]
  simp [signs, Nat.choose_eq_fast_choose]

theorem coeff_cast (o : Orb) (side : Bool) : (coeffQ o side : ℝ) = coeff o side 0 := by
  unfold coeffQ coeff
  split_ifs <;> simp

theorem jet_cast (u : Product) (k h : ℕ) : (jetQ u k h : ℝ) = planeJet u k h := by
  simp [jetQ, planeJet, signs_cast]

theorem moment_cast (u v : Powers) : (momentQ u v : ℝ) = gaussian u v := by
  unfold momentQ gaussian
  split_ifs <;> simp

theorem overlap_cast (u v : Product) (k h : ℕ) :
    (overlapQ u v k h : ℝ) = overlap u v k h 0 := by
  simp [overlapQ, jet_cast, moment_cast, overlap_zero]

theorem contact_cast (p : ℕ) (x y : Pair) : (contactQ p x y : ℝ) = contact p x y 0 := by
  simp [contactQ, contact, scaleQ, scale, coeff_cast, overlap_cast,
    weight_zero, StaticD01.planeWeight, Rat.cast_sum]

end
end FQHEResearch.StaticD07.Q
