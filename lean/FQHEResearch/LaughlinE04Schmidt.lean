import FQHEResearch.LaughlinE04Cross
import FQHEResearch.LaughlinE04Matrix

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial
variable {a b m L M d S U flux : ℕ}

/-- Spinors are (1,x_i) in the north chart and (y_j,1) in the south chart.
Order the southern pairs oppositely, fixing a single overall phase. -/
def polarWave (a b m : ℕ) : PairRing a b :=
  (deltaAt (xCoord a b) * deltaAt (yCoord a b) *
    ∏ j, ∏ i, (1 - xCoord a b i * yCoord a b j)) ^ m

lemma polar_factorization (a b m : ℕ) :
    polarWave a b m =
      north a b (delta a ^ m) * (south a b (delta b ^ m) * mixed a b m) := by
  have hy : south a b ∘ X = yCoord a b := by
    funext i
    simp [south,yCoord]
  rw [polarWave, mul_pow, mul_pow, mul_assoc, mixed, prod_pow, map_pow, map_pow,
      delta, delta, map_deltaAt, map_deltaAt, hy]
  rfl

/-- The normalized polar occupation matrix, using bare polynomial coefficients
and the reciprocal square roots of the binomial orbital weights. -/
def schmidt (a b m L M S U flux : ℕ) :
    Matrix (Occupation a L S) (Occupation b M U) ℝ :=
  Matrix.of fun I J => normFactor flux I.val * normFactor flux J.val *
    coeff I.val (coeff J.val (polarWave a b m))

def sample (m flux : ℕ) (i : Expo a) (j : Expo b) : PairRing a b →ₗ[ℝ] ℝ :=
  normFactor flux j • ((amplitude flux m i).comp
    (((lcoeff (P a) j).comp
      (LinearMap.mul (P a) (PairRing a b) (south a b (delta b ^ m)))).restrictScalars ℝ))

theorem sample_mixed (I : Occupation a L S) (J : Occupation b M U) :
    schmidt a b m L M S U flux I J = sample m flux I.val J.val (mixed a b m) := by
  rw [schmidt, Matrix.of_apply, polar_factorization, north, coeff_C_mul]
  rw [mul_comm (normFactor flux I.val), mul_assoc]
  rfl

theorem sample_simple (i : Expo a) (j : Expo b) (w : List ℕ) :
    sample m flux i j (simpleTensor a b w) =
      amplitude flux m i (ps a w) * amplitude flux m j (ps b w) := by
  change normFactor flux j * amplitude flux m i
    (coeff j (south a b (delta b ^ m) * simpleTensor a b w)) = _
  rw [simpleTensor, mul_left_comm, ← map_mul, north, coeff_C_mul, south, coeff_map,
      mul_comm (ps a w), ← smul_eq_C_mul, map_smul, smul_eq_mul, amplitude_apply flux m j]
  ring

theorem amplitude_zero {e : Expo a} {w : List ℕ}
    (he : ∑ i, e i ≠ m * a.choose 2 + wt w) : amplitude flux m e (ps a w) = 0 := by
  rw [sum_exponents] at he
  rw [amplitude_apply]
  apply mul_eq_zero_of_right
  by_contra hz
  exact he (((delta_homogeneous a m).mul (ps_homogeneous a w)) hz)

theorem schmidt_expansion (a b m L M d flux : ℕ) :
    schmidt a b m L M (m*a.choose 2+d) (m*b.choose 2+d) flux =
      spectral a b m L M d flux := by
  ext I J
  rw [sample_mixed, mixed_expansion, map_sum, sum_eq_single d]
  · rw [map_moment]
    exact moment_congr _ _ fun w _ => sample_simple _ _ w
  · intro j _ hj
    rw [map_moment]
    apply moment_zero
    intro w hw
    rw [sample_simple, amplitude_zero (e := I.val) (by rw [I.property.2.2, hw]; omega),
        zero_mul]
  · intro hd
    rw [← marked_coeff, Polynomial.not_mem_support_iff.mp hd, map_zero]

end FQHEResearch.LaughlinE04
