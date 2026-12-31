import FQHEResearch.StaticD04AxisOccupied
import FQHEResearch.StaticD05Gram

/-! Operator Gram bound for the genuine family of fixed-occupation
projections. Applies to every input, not only the constructed trial. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane StaticD05 StaticD07 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Gram estimate for arbitrary orthogonally extracted pieces
of one vector. We deliberately use the already formalized cardinal
factor (rather than cardinal minus one); both tend to one as η→0. -/
theorem orthogonalExtract_mass (η : ℝ) (hη : 0≤η) (v : I→E) (f : E)
    (hsep : StaticD05.Four.Separated η v)
    (hex : ∀ i,⟪v i,f⟫_ℂ=⟪v i,v i⟫_ℂ) :
    StaticD05.Four.mass v ≤
      (1+(Fintype.card I:ℝ)*η)*‖f‖^2 := by
  let w := ∑ i : I,v i
  let d := StaticD05.Four.mass v
  have hD : 0≤d := StaticD05.Four.mass_nonneg v
  have hw : ‖w‖^2 ≤ (1+(Fintype.card I:ℝ)*η)*d := by
    have h := (abs_le.mp (StaticD05.Four.gram_error hη hsep)).2
    change ‖w‖^2-d ≤ (Fintype.card I:ℝ)*η*d at h
    linarith
  have hIn : (⟪w,f⟫_ℂ).re=d := by
    unfold w d StaticD05.Four.mass
    rw [sum_inner,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hex i]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (v i)).symm
  have hC := (Complex.abs_re_le_norm (⟪w,f⟫_ℂ)).trans (norm_inner_le_norm w f)
  rw [hIn,abs_of_nonneg hD] at hC
  by_cases hz : d=0
  · change d ≤ _
    rw [hz]
    positivity
  · have hd : 0<d := lt_of_le_of_ne hD (fun h => hz h.symm)
    change d ≤ _
    apply le_of_mul_le_mul_right _ hd
    calc
      d*d = d^2 := by ring
      _ ≤ (‖w‖*‖f‖)^2 := pow_le_pow_left₀ hD hC 2
      _ ≤ ((1+(Fintype.card I:ℝ)*η)*d)*‖f‖^2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = _ := by ring

variable {s : ℕ}

/-- D.20 Gram part, with the exact original high-occupation maps.
The residual degree bound d−n≤D suffices regardless of lifted norm. -/
theorem axisOccupiedProject_mass (A : I→Axis s) (hu : ∀ i,dot (A i) (A i)=1)
    {ρ : ℝ} (hρ : 0≤ρ) (hpair : ∀ i j,i≠j → |dot (A i) (A j)|≤ρ)
    {d n D : ℕ} (hd : d-n≤D) (hn : D≤n) {f : P s} (hf : f.IsHomogeneous d) :
    (∑ i : I,‖axisOccupiedProject (A i) n f‖^2) ≤
      (1+(Fintype.card I:ℝ)*eta ρ D n)*‖f‖^2 := by
  apply orthogonalExtract_mass (eta ρ D n) (eta_nonneg hρ)
    (fun i=>axisOccupiedProject (A i) n f) f
  · intro i j hij
    have h := axisOccupiedProject_overlap (hu i) (hu j) (hpair i j hij) hd hn hf hf
    simpa only [mul_assoc] using h
  · intro i
    exact axisOccupiedProject_inner_self (A i) (hu i) n f

end
end FQHEResearch.StaticD04
