import FQHEResearch.StaticD03Free
import FQHEResearch.StaticD01Minimum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A coordinate realization of D.3. Orbital normalizations are
already in the entries. The Euclidean scalar product here is used
only to project away the free coordinates when taking a Schur value. -/

namespace FQHEResearch.StaticD03.Sphere
open LinearMap StaticD01
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

abbrev CoeffSpace (I : Type) [Fintype I] := EuclideanSpace ℂ I

def hermitianPart (H : CoeffSpace I →ₗ[ℂ] CoeffSpace I) :=
  ((1/2:ℝ) : ℂ) • (H + adjoint H)

theorem hermitian_symm (H : CoeffSpace I →ₗ[ℂ] CoeffSpace I) :
    (hermitianPart H).IsSymmetric := by
  intro x y
  simp only [hermitianPart, smul_apply, add_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, Complex.conj_ofReal, adjoint_inner_left, adjoint_inner_right]
  rw [add_comm]

theorem hermitian_energy (H : CoeffSpace I →ₗ[ℂ] CoeffSpace I) (x : CoeffSpace I) :
    energy (hermitianPart H) x = energy H x := by
  simp only [energy,hermitianPart, smul_apply, add_apply, inner_smul_right, inner_add_right,
    adjoint_inner_right]
  rw [← inner_conj_symm x (H x)]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, zero_mul, sub_zero]
  ring

variable {U : Type} (K : U → U → ℝ) (u : I → U)

def coeffOp : CoeffSpace I →ₗ[ℂ] CoeffSpace I :=
  hermitianPart (Matrix.toEuclideanLin (fun i j => (K (u i) (u j) : ℂ)))

theorem coeff_energy (z : CoeffSpace I) :
    energy (coeffOp K u) z =
    Chart.quad K u (fun i => (z i).re) + Chart.quad K u (fun i => (z i).im) := by
  rw [coeffOp,hermitian_energy,energy,EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i, (∑ j, (K (u i) (u j) : ℂ) * z j) * star (z i)).re = _
  simp only [Chart.quad, Finset.sum_mul, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem coeff_positive (h : PSD K) : Positive (coeffOp K u) := by
  refine ⟨hermitian_symm _,fun z => ?_⟩
  rw [coeff_energy]
  exact add_nonneg (h _ u _) (h _ u _)

end
end FQHEResearch.StaticD03.Sphere