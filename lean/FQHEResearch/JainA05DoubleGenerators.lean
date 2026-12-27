import FQHEResearch.JainA05DoubleImage

/-! Paper I, §10. Exact generators of both types in (min:doublelift),
with the interleaved row order. The sign of a row order and the raw
derivative factorials disappear on passing to the linear image. -/

open MvPolynomial
namespace FQHEResearch.JainA05DoubleGenerators
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05DoublePair
open FQHEResearch.JainA05FiveBlocks
open FQHEResearch.JainA05FiveJets
open FQHEResearch.JainA05FiveRead
open FQHEResearch.JainA05FiveFactor
open FQHEResearch.JainA05DoubleImage

variable {p : ℕ}

noncomputable def altPower (i j : ℕ) : Ring3 :=
  x₁^i*x₂^j-x₂^i*x₁^j

theorem specialize_alt (i j : ℕ) (u v : ℂ) :
    specialize u v (altPower i j) = C (u^i*v^j-v^i*u^j) := by simp [altPower]

theorem beta_ne (p : ℕ) : beta p ≠ 0 := by
  have he : beta p = ((3*(p:ℝ)+1)/2 : ℝ) := by
    unfold beta c
    push_cast
    ring
  rw [he]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem quad_mem (hp : 1 ≤ p) (i j : ℕ) : quad * altPower i j ∈ image p := by
  have hc := chargedPowerPairScalar_ne p hp 1 one_ne_zero
  apply image_of_read hp (localDet_mem p (eRows p i j)) (pow_ne_zero 2 hc)
  intro u v
  rw [readTwo_det hp,det_E]
  simp only [map_mul,map_pow,specialize_last,specialize_delta,specialize_quad,specialize_alt,
    MvPolynomial.smul_eq_C_mul]
  ring

theorem lin_mem (hp : 1 ≤ p) (i j : ℕ) : lin * altPower i j ∈ image p := by
  have hc := chargedPowerPairScalar_ne p hp 1 one_ne_zero
  apply image_of_read hp (localDet_mem p (dRows p i j))
    (mul_ne_zero (pow_ne_zero 2 hc) (beta_ne p))
  intro u v
  rw [readTwo_det hp,det_D]
  simp only [map_mul,map_pow,specialize_last,specialize_delta,specialize_lin,specialize_alt,
    MvPolynomial.smul_eq_C_mul]
  ring

theorem alt_mul_sum (i j : ℕ) :
    (x₁+x₂) * altPower i j = altPower (i+1) j + altPower i (j+1) := by
  simp only [altPower,pow_succ]
  ring

/-- Multiplication by y is synthesized using the restricted total
power sum and the two index shifts on the alternating numerator. -/
theorem with_singleton (hp : 1 ≤ p) {g : Ring3}
    (hg : ∀ i j, g * altPower i j ∈ image p) (k i j : ℕ) :
    g * (altPower i j * y^k) ∈ image p := by
  induction k generalizing i j with
  | zero => simpa using hg i j
  | succ k ih =>
    have h := (image p).add_mem (ih (i+1) j) (ih i (j+1))
    rw [← mul_add,← add_mul,← alt_mul_sum] at h
    have he := (image p).sub_mem (total_mul hp (ih i j)) ((image p).add_mem h h)
    convert he using 1
    ring

end FQHEResearch.JainA05DoubleGenerators
