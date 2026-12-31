import FQHEResearch.StaticD04CoordinateCreation
import FQHEResearch.StaticD05PairZero
import FQHEResearch.StaticD05ActualRowUniform

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s d : ℕ}

theorem pair_difference_creation_sq {i j : Fin s} (hne : i≠j) (f : P s) :
    ‖(X j-X i)*f‖^2=2*‖f‖^2+‖pderiv j f-pderiv i f‖^2 := by
  let D : P s := X j-X i
  let L : P s→P s := fun g=>pderiv j g-pderiv i g
  have hadj (g h : P s) : ⟪D*g,h⟫_ℂ=⟪g,L h⟫_ℂ := by
    dsimp [D,L]
    rw [sub_mul,inner_sub_left,inner_X,inner_X,inner_sub_right]
  have hcomm : L (D*f)=2*f+D*L f := by
    dsimp [L,D]
    simp only [pderiv_mul,map_sub,pderiv_X_self,pderiv_X_of_ne hne,pderiv_X_of_ne hne.symm]
    ring
  have hself (g : P s) : (⟪g,g⟫_ℂ).re=‖g‖^2 :=
    (norm_sq_eq_re_inner (𝕜:=ℂ) g).symm
  have hcross : (⟪f,D*L f⟫_ℂ).re=‖L f‖^2 := by
    rw [← inner_conj_symm f (D*L f),hadj,Complex.conj_re,hself]
  change ‖D*f‖^2=_
  calc
    _ = (⟪D*f,D*f⟫_ℂ).re := (hself _).symm
    _ = _ := by
      rw [hadj,hcomm,inner_add_right,show (2:P s)*f=(2:ℂ)•f by
        rw [← C_mul',map_ofNat],inner_smul_right,Complex.add_re,hcross]
      norm_num [Complex.mul_re,hself,L]

theorem pair_difference_creation_bound {i j : Fin s} (hne : i≠j)
    {f : P s} (hf : f.IsHomogeneous d) :
    ‖(X j-X i)*f‖^2≤2*((d:ℝ)+1)*‖f‖^2 := by
  have hsum : ‖pderiv i f‖^2+‖pderiv j f‖^2≤(d:ℝ)*‖f‖^2 := by
    rw [← derivative_mass hf]
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (s:={i,j}) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)
      (fun k _ _=>sq_nonneg ‖pderiv k f‖)
    simpa [Finset.sum_insert,hne] using h
  have ht := norm_sub_le (pderiv j f) (pderiv i f)
  have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
  rw [pair_difference_creation_sq hne]
  nlinarith [sq_nonneg (‖pderiv i f‖-‖pderiv j f‖)]

theorem tk_boost_atom_norm_sq {i j : Fin s} (hne : i≠j)
    {f : P s} (hf : f.IsHomogeneous d) :
    ‖C (multiplier 1)*(X j-X i)*f‖^2≤((d:ℝ)+1)/8*‖f‖^2 := by
  have H := pair_difference_creation_bound hne hf
  rw [mul_assoc,C_mul',norm_smul,mul_pow,show multiplier 1=(1/4:ℂ) by norm_num [multiplier],
    norm_div,norm_one,show ‖(4:ℂ)‖=4 by norm_num]
  nlinarith

end
end FQHEResearch.StaticD05
