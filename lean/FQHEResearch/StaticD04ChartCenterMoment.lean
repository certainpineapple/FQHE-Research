import FQHEResearch.StaticD05GaussianMixedField
import FQHEResearch.StaticD05PairCenterChart
import FQHEResearch.StaticD03ChartJet

/-! Exact pair-centre mixed moments, with arbitrary guiding polynomial
spectators. The repeated centre is smaller by sqrt(2), not a unit
single-particle Gaussian; the resulting factor two is essential. -/
namespace FQHEResearch.StaticD05.Sector
open MeasureTheory StaticD03.Plane StaticD01 StaticD04 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {n : ℕ}

def chartCenterValue (i : Fin n) (w : StaticD03.Chart.Powers)
    (f : P n) (u : Sample n) : ℂ :=
  (gaussian i u i)^w.z * star (gaussian i u i)^w.bar * evaluate u f

theorem chart_center_scalar (i : Fin n) (w : StaticD03.Chart.Powers)
    (f : P n) :
    chartCenterValue i w f =
      (pairRoot:ℂ)^(w.z+w.bar) • barGuiding i w.bar (X i^w.z*f) := by
  funext u
  simp only [chartCenterValue,gaussian_pair_center,Pi.smul_apply,smul_eq_mul,
    barGuiding,map_mul,map_pow,star_mul',Complex.star_def,Complex.conj_ofReal,
    pow_add,mul_pow]
  change _ = _
  have he : evaluate u (X i) = Four.sample (u i) := by simp [evaluate]
  rw [he]
  ring

theorem chart_center_bracket (i : Fin n) (w v : StaticD03.Chart.Powers)
    (f g : P n) :
    guidingBracket (chartCenterValue i w f) (chartCenterValue i v g) =
      (pairRoot:ℂ)^(w.z+w.bar+v.z+v.bar) *
        ⟪X i^(w.z+v.bar)*f, X i^(v.z+w.bar)*g⟫_ℂ := by
  rw [chart_center_scalar,chart_center_scalar,guiding_bracket_scale]
  have hl : guidingBracket ((pairRoot:ℂ)^(w.z+w.bar) •
        barGuiding i w.bar (X i^w.z*f))
      (barGuiding i v.bar (X i^v.z*g)) =
      (pairRoot:ℂ)^(w.z+w.bar) *
        guidingBracket (barGuiding i w.bar (X i^w.z*f))
          (barGuiding i v.bar (X i^v.z*g)) := by
    rw [guiding_bracket_swap,guiding_bracket_scale,star_mul']
    rw [← guiding_bracket_swap]
    simp [star_pow,Complex.star_def,Complex.conj_ofReal]
    <;> ring
  rw [hl]
  change _ * (_ * (∫ u, star (barGuiding i w.bar (X i^w.z*f) u) *
      barGuiding i v.bar (X i^v.z*g) u ∂sphere n)) = _
  rw [bar_guiding_inner]
  simp only [pow_add]
  rw [show X i ^ v.bar * (X i ^ w.z * f) =
      X i ^ w.z * (X i ^ v.bar * f) by ring]
  rw [show X i ^ w.bar * (X i ^ v.z * g) =
      X i ^ v.z * (X i ^ w.bar * g) by ring]
  ring

private theorem chart_center_single_mass (i : Fin n) (k : ℕ) :
    mass (Finsupp.single i k : Index n) = (k.factorial:ℝ) := by
  unfold mass
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Finsupp.single_eq_same]
  have h : ∏ j ∈ Finset.univ.erase i,
      (Nat.factorial ((Finsupp.single i k : Index n) j):ℝ) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hne : i≠j := Ne.symm (Finset.mem_erase.mp hj).1
    rw [Finsupp.single_eq_of_ne hne]
    simp
  rw [h,mul_one]

theorem chart_center_moment (i : Fin n) (w v : StaticD03.Chart.Powers) :
    guidingBracket (chartCenterValue i w 1) (chartCenterValue i v 1) =
      (2:ℂ) * (StaticD03.Chart.gaussian w v : ℂ) := by
  rw [chart_center_bracket,mul_one,mul_one]
  rw [X_pow_eq_monomial,X_pow_eq_monomial,inner_monomial,coeff_monomial]
  by_cases h : w.z+v.bar = v.z+w.bar
  · rw [if_pos (congrArg (Finsupp.single i) h.symm),chart_center_single_mass]
    have h' : w.z+w.bar+v.z+v.bar = 2*(w.z+v.bar) := by omega
    have hr : (pairRoot:ℂ)^2 = 1/2 := by
      rw [← Complex.ofReal_pow,pair_root_sq]; push_cast; rfl
    rw [h',pow_mul,hr]
    simp [StaticD03.Chart.gaussian,show w.z+v.bar = w.bar+v.z by omega,
      pow_succ,div_pow]
    <;> ring
  · have he : (Finsupp.single i (v.z+w.bar) : Index n) ≠
        Finsupp.single i (w.z+v.bar) := by
      intro he
      exact h (by simpa using (congrArg (fun m : Index n => m i) he).symm)
    rw [if_neg he]
    simp [StaticD03.Chart.gaussian,show w.z+v.bar ≠ w.bar+v.z by omega]

end
end FQHEResearch.StaticD05.Sector
