import FQHEResearch.JainK01Projection

/-! Paper II, (II.1), (A.1). Exact coefficient identity for the
whole polynomial, including the common projection factor. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainK01Shell
open FQHEResearch
open JainK01Tensor JainK01Sphere JainK01Rows JainK01Alternant JainK01Projection
open JainA02PhysicalDelta JainA02RelativeIdeal JainA08Orbit JainA08Occupation

variable {N n p : ℕ}

theorem scaled_assignment (s : Shell N n) (hn : 3 ≤ n) (p : ℕ)
    (σ : Perm (Index N)) (x : Exp N) :
    scale (flux n p) ^ (N+1) * applyRows ((physicalRow (flux n p) ∘ s) ∘ σ)
      (Delta N ^ p) x = applyRows ((shellRow (flux n p) ∘ s) ∘ σ) (Delta N ^ p) x := by
  rw [apply_sum,apply_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [mul_left_comm,show scale (flux n p) ^ (N+1) =
    ∏ _i : Index N, scale (flux n p) by simp [Index],← Finset.prod_mul_distrib]
  apply congrArg (_ * ·)
  exact Finset.prod_congr rfl fun i _ => row_scaled _ _ _ _ (input_bound s hn p d hd i _)

/-- Full determinant identity. The left side uses actual chart
overlaps and the right side only shifted degree-two row matrices. -/
theorem physical_projected (s : Shell N n) (hn : 3 ≤ n) (p : ℕ) :
    scale (flux n p) ^ (N+1) • coordinates N (wave s p).val =
      slater (shellRow (flux n p) ∘ s) (Delta N ^ p) := by
  rw [wave_all,slater,slater,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [smul_comm]
  exact congrArg (character 2 σ • ·) (funext (scaled_assignment s hn p σ))

theorem wave_statistics (s : Shell N n) (hp : 1 ≤ p) : Statistics p (wave s p).val := by
  rw [statistics_coordinates,wave_all,slater_alt hp]
  exact alt_symmetry _ _

/-- (B.1) with the weights of (A.1) for every labelled output. -/
theorem physical_coeff (s : Shell N n) (hn : 3 ≤ n) (p : ℕ) (x : Exp N) :
    scale (flux n p) ^ (N+1) * coeff (exponent x) (wave s p).val =
      ∑ σ : Perm (Index N), ((Perm.sign σ : ℤ) : ℂ) *
        ∑ d ∈ (Delta N ^ p).support, coeff d (Delta N ^ p) *
          ∏ i, if x i + (s (σ i)).2.val = d i + (s (σ i)).1.val then
            weight (flux n p) (s (σ i)).2 (x i) else 0 := by
  have h := congrFun (physical_projected s hn p) x
  rw [slater,Finset.sum_apply] at h
  simp only [Pi.smul_apply,smul_eq_mul,apply_sum,character,show 2-1 = 1 from rfl,pow_one] at h
  exact h

theorem three_sevenths_flux (n : ℕ) (hn : 3 ≤ n) : flux n 2 = 7*n-5 := by
  unfold flux
  omega

end FQHEResearch.JainK01Shell
