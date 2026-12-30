import FQHEResearch.StaticD02Projection

/-! The LLL coefficient polynomial is a faithful readout, without a size condition. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

open JainSphereChart JainSphereProjectionActual

theorem read_coeff (x : lowest p (q+1) (p*q+m)) (r : Fin (q+1) → Fin (p*q+m+1)) :
    MvPolynomial.coeff (chargedExponentVector (fun i => (r i).val)) (read p m q x) =
      overlap p _ _ x r / ∏ i, chartInner
        (hol (p*q+m-(r i).val) (r i).val) (hol (p*q+m-(r i).val) (r i).val) := by
  rw [read, MvPolynomial.coeff_sum, Finset.sum_eq_single r]
  · simp
  · intro j _ h
    have hn : chargedExponentVector (fun i => (j i).val) ≠
        chargedExponentVector (fun i => (r i).val) := by
      intro he
      apply h
      funext i
      exact Fin.ext (by simpa [chargedExponentVector] using DFunLike.congr_fun he i)
    simp [MvPolynomial.coeff_monomial, hn, Ne.symm hn]
  · simp

theorem read_injective (p m q : ℕ) : Function.Injective (read p m q) := by
  intro x y h
  have he : overlap p _ _ x.val = overlap p _ _ y.val := by
    funext r
    have hc := read_coeff x r
    rw [h, read_coeff] at hc
    exact (div_left_inj' (chargedB01OutputBasis_norm_ne _ r)).mp hc.symm
  have hx := (fixed_LLL x.val y).mpr he
  rw [Submodule.orthogonalProjection_mem_subspace_eq_self] at hx
  exact hx

/-- Remove the common denominator of B.3. -/
def scaled (p m q : ℕ) (x : lowest p (q+1) (p*q+m)) : Poly (q+1) :=
  MvPolynomial.C ((((p*q+m : ℕ) : ℂ) + 2)^(q+1)) * read p m q x

theorem scaled_injective (p m q : ℕ) : Function.Injective (scaled p m q) := by
  intro x y h
  apply read_injective p m q
  have hn : (((p*q+m : ℕ) : ℂ) + 2) ≠ 0 := by
    exact_mod_cast (show p*q+m+2 ≠ 0 by omega)
  letI : NoZeroDivisors (Poly (q+1)) := finiteMvPolynomial_noZeroDivisors ℂ (q+1)
  exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (pow_ne_zero (q+1) hn)) h

end
end FQHEResearch.StaticD02
