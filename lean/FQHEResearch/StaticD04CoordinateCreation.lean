import FQHEResearch.StaticD04OrthonormalRotate

/-! Creation of one coordinate is bounded by sqrt(d+1) on degree d.
The exact adjoint identity is independent of particle number. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04 InnerProductSpace ComplexConjugate
noncomputable section

variable {s d : ℕ}

theorem coordinate_mul_norm_sq (i : Fin s) (f : P s) :
    ‖X i*f‖^2 = ‖f‖^2 + ‖pderiv i f‖^2 := by
  have self_re (g : P s) : (⟪g,g⟫_ℂ).re = ‖g‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) g).symm
  have he : (⟪f,X i*pderiv i f⟫_ℂ).re = ‖pderiv i f‖^2 := by
    rw [← inner_conj_symm f (X i*pderiv i f),inner_X,Complex.conj_re,
      self_re]
  calc
    _ = (⟪X i*f,X i*f⟫_ℂ).re := (self_re _).symm
    _ = (⟪f,pderiv i (X i*f)⟫_ℂ).re := congrArg Complex.re (inner_X i f (X i*f))
    _ = _ := by rw [pderiv_mul,pderiv_X_self,one_mul,inner_add_right,
      Complex.add_re,self_re,he]

theorem coordinate_mul_norm (i : Fin s) {f : P s} (hf : f.IsHomogeneous d) :
    ‖X i*f‖ ≤ Real.sqrt ((d:ℝ)+1) * ‖f‖ := by
  have hd : ‖pderiv i f‖^2 ≤ (d:ℝ)*‖f‖^2 := by
    rw [← derivative_mass hf]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖pderiv j f‖)
      (Finset.mem_univ i)
  apply le_of_sq_le_sq _ (by positivity)
  rw [coordinate_mul_norm_sq,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (d:ℝ)+1)]
  nlinarith

theorem coordinate_mul_norm_poly (i : Fin s) {f : P s} (hf : f.IsHomogeneous d) :
    ‖X i*f‖ ≤ ((d:ℝ)+1)*‖f‖ := by
  refine (coordinate_mul_norm i hf).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity : 0 ≤ (d:ℝ)+1)]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

end
end FQHEResearch.StaticD04
