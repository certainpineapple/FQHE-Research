import FQHEResearch.StaticD04ChartComplexBasisSector
import FQHEResearch.StaticD04AllPUniformCOM

/-! Exact full physical local constrained minimum in the original
normalized occupation coordinates. Uniform COM projection subsequently
removes the center oscillator without changing the minimum. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03 StaticD03.Plane StaticD03.Chart StaticD01 StaticD04 MvPolynomial
noncomputable section
variable {n l d : ℕ} {ι : Type} [Fintype ι]

def localNormFactor (n : ℕ) : ℂ := 1/(Real.sqrt (n.factorial:ℝ):ℂ)

theorem local_norm_factor_ne (n : ℕ) : localNormFactor n≠0 := by
  unfold localNormFactor
  exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.factorial_pos n))).ne')

theorem complex_signed_scale (p : ℕ) (u : ι → Word (n+1))
    (x : ι → ℂ) (c : ℂ) :
    complexSignedGuiding p u (fun a=>c*x a) =
      c • complexSignedGuiding p u x := by
  funext b
  simp only [complexSignedGuiding,Pi.smul_apply,Finset.smul_sum,smul_smul,mul_assoc]

theorem normalized_complex_repr (p : ℕ) (u : ι → Word (n+1)) (x : ι → ℂ) :
    normalizedComplexGuiding p u x =
      complexSignedGuiding p u (fun a=>localNormFactor (n+1)*x a) := by
  rw [complex_signed_scale]
  rfl

def fullLocalLifts (l d : ℕ) (f : P (n+1)) : Set (Wave (n+1)) :=
  {F | F (fun _=>false)=f ∧ Statistics l F ∧ Degree d F}

def relativeLocalLifts (l d : ℕ) (f : P (n+1)) : Set (Wave (n+1)) :=
  {F | F∈Lifts d f ∧ Statistics l F}

def localEnergy (p : ℕ) (F : Wave (n+1)) : ℝ :=
  ∑ e : StaticD01.Pair (n+1), StaticD05.contact e.val.1 e.val.2 p F

theorem local_energy_nonneg (p : ℕ) (F : Wave (n+1)) : 0≤localEnergy p F :=
  Finset.sum_nonneg fun e _=>contact_nonneg e.val.1 e.val.2 F

theorem normalized_local_lifts_image {f : P (n+1)} (A : Sector l d f ι) :
    fullLocalLifts l d (localNormFactor (n+1) • f) =
      normalizedComplexGuiding (l+1) A.words ''
        StaticD04.ChartBinding.fixedComplex A.localBlock.low A.input := by
  ext F
  constructor
  · rintro ⟨hF,hs,hd⟩
    obtain ⟨x,hx⟩:=complex_guiding_spans A.basis hs hd
    let y : ι → ℂ := fun a=>(localNormFactor (n+1))⁻¹*x a
    have he : normalizedComplexGuiding (l+1) A.words y=F := by
      rw [normalized_complex_repr]
      convert hx using 2
      funext a
      simp [y,← mul_assoc,local_norm_factor_ne]
    refine ⟨y,?_,he⟩
    have hy : complexSignedGuiding (l+1) A.words y (fun _=>false)=f := by
      have H := congrFun he (fun _=>false)
      change localNormFactor (n+1) • complexSignedGuiding (l+1) A.words y _ = _ at H
      rw [hF] at H
      exact smul_right_injective _ (local_norm_factor_ne _) H
    exact complex_signed_fixed_low A y hy
  · rintro ⟨x,hx,rfl⟩
    refine ⟨?_,?_,?_⟩
    · change localNormFactor (n+1) • complexSignedGuiding (l+1) A.words x _ = _
      rw [complex_signed_fixed_low_converse A x hx]
    · rw [normalized_complex_repr]
      exact complex_signed_statistics _ _
    · rw [normalized_complex_repr]
      exact complex_signed_degree _ A.basis.degree _

theorem local_chart_minimum {f : P (n+1)} (A : Sector l d f ι) :
    minimum (localEnergy (l+1)) (fullLocalLifts l d (localNormFactor (n+1) • f)) =
      minimum (A.localBlock.contact 0) (fixed A.localBlock.low A.input) := by
  rw [normalized_local_lifts_image A]
  unfold minimum
  rw [Set.image_image]
  have he : (fun x=>localEnergy (l+1) (normalizedComplexGuiding (l+1) A.words x)) =
      StaticD04.ChartBinding.complexCost (A.localBlock.contact 0) := by
    funext x
    exact exact_complex_signed_energy l A.words x
  rw [he]
  exact StaticD04.ChartBinding.exact_complex_fixed_minimum _ A.localBlock.planar _ _

end
end FQHEResearch.StaticD05.ChartBinding
