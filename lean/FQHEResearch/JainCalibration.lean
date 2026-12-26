import FQHEResearch.JainNormal
import FQHEResearch.JainLocalTransfer

namespace FQHEResearch.JainCalibration
open FQHEResearch
open FQHEResearch.JainLocalTransfer

/-- N=6 and N=8 calibration evaluated from the explicit finite
weighted-chain model; no assumed coefficient equalities. The indexing
of physical Slater coefficients by these weighted chains is a separate
obligation from the algebra here. -/
noncomputable def weightedU (q : ℝ) : ℝ × ℝ × ℝ :=
  (0, (parameter q)^2,
    (parameter q)^2*dSegment q 0 (2/parameter q) (2/parameter q))

noncomputable def weightedV (q : ℝ) : ℝ × ℝ × ℝ :=
  ((parameter q)^2, (parameter q)^2*dSegment q 0 1 (2/parameter q),
    (parameter q)^2*dSegment q 1 (2/parameter q) (2/parameter q))

/-- Paper I (19), six-particle calibration, derived from Eq. (10)
for the weighted chain rather than supplied as coefficients. -/
theorem weightedU_exact (q : ℝ) (hq : q ≠ 0) (hx : parameter q ≠ 0) :
    weightedU q = colU (parameter q) := by
  simp only [weightedU,colU,Prod.mk.injEq]
  rw [dSegment_all q hq hx 0]
  constructor
  · trivial
  · constructor
    · trivial
    · norm_num <;> field_simp [hx] <;> ring

/-- Paper I (19), eight-particle calibration. -/
theorem weightedV_exact (q : ℝ) (hq : q ≠ 0) (hx : parameter q ≠ 0) :
    weightedV q = colV (parameter q) := by
  simp only [weightedV,colV,Prod.mk.injEq]
  rw [(dSegment_endpoint q hq hx 0).2,dSegment_all q hq hx 1]
  constructor
  · trivial
  · constructor
    · norm_num
      <;> ring
    · norm_num <;> field_simp [hx] <;> ring

/-- The two columns are independent whenever the physical parameter is
nonzero; the first two component equations already force zero scalars. -/
theorem calibration_independent (x : ℝ) (hx : x ≠ 0) (a b : ℝ)
    (hA : a*(colU x).1+b*(colV x).1 = 0)
    (hB : a*(colU x).2.1+b*(colV x).2.1 = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b*x^2=0 := by simpa [colU,colV] using hA
  have hb0 : b=0 := (mul_eq_zero.mp hb).resolve_right (pow_ne_zero 2 hx)
  have ha : a*x^2=0 := by simpa [colU,colV,hb0] using hB
  exact ⟨(mul_eq_zero.mp ha).resolve_right (pow_ne_zero 2 hx),hb0⟩

/-- Exact Eq. (17) to Eq. (20) under the physically required E=-4A
condition, without assuming E=-4A holds on every relative polynomial. -/
theorem reduce_C (p a00 a01 a10 a11 : ℝ)
    (hE : a10+(p+1)*a00 = -4*a00) :
    a11+(p+1)*(a01+a10)+(p+1)^2*a00 =
      a11+(p+1)*a01-4*(p+1)*a00 := by
  calc
    _ = a11+(p+1)*a01+(p+1)*(a10+(p+1)*a00) := by ring
    _ = _ := by rw [hE]; ring

end FQHEResearch.JainCalibration
