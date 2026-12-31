import FQHEResearch.StaticD04AxisProjectionGram

/-! Sharp original D.19 Gram factor g−1, obtained by omitting
the exactly-zero diagonal terms rather than bounding them again.
This distinction matters for the finite p=2/M=200 threshold. -/
namespace FQHEResearch.StaticD05.Four
open scoped ComplexInnerProductSpace
noncomputable section
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem sharp_gram_error (ε : ℝ) (hε : 0≤ε) (v : I → E) (h : Separated ε v) :
    |‖∑ i,v i‖^2-mass v| ≤ ((Fintype.card I:ℝ)-1)*ε*mass v := by
  classical
  let δ (i j : I) := (⟪v i,v j⟫).re-if j=i then ‖v i‖^2 else 0
  let g (i j : I) := ε*(‖v i‖^2+‖v j‖^2)/2
  have hδ (i j : I) : |δ i j|≤g i j-(if j=i then ε*‖v i‖^2 else 0) := by
    by_cases he : j=i
    · subst j
      rw [show δ i i=0 by
        unfold δ
        rw [if_pos rfl]
        exact sub_eq_zero.mpr (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm,if_pos rfl,abs_zero]
      unfold g
      ring_nf
      rfl
    · simp only [δ,if_neg he,sub_zero]
      apply ((Complex.abs_re_le_norm _).trans (h i j (Ne.symm he))).trans
      unfold g
      nlinarith [mul_nonneg hε (sq_nonneg (‖v i‖-‖v j‖))]
  have hs : ‖∑ i,v i‖^2-mass v=∑ i,∑ j,δ i j := by
    have hh : (⟪∑ i,v i,∑ i,v i⟫).re=‖∑ i,v i‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) _
    rw [← hh,sum_inner]
    simp [δ,inner_sum,Complex.re_sum,Finset.sum_sub_distrib,mass]
  rw [hs]
  calc
    _ ≤ ∑ i,∑ j,(g i j-(if j=i then ε*‖v i‖^2 else 0)) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun i _=>(Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _=>hδ i j)
    _ = _ := by
      simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      unfold g
      simp only [← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
        nsmul_eq_mul,Finset.card_univ,mass]
      ring

end
end FQHEResearch.StaticD05.Four

namespace FQHEResearch.StaticD04
open StaticD03.Plane StaticD05 StaticD07 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem orthogonalExtract_mass_sharp (η : ℝ) (hη : 0≤η) (v : I→E) (f : E)
    (hsep : StaticD05.Four.Separated η v)
    (hex : ∀ i,⟪v i,f⟫_ℂ=⟪v i,v i⟫_ℂ)
    (hn : 1≤Fintype.card I) :
    StaticD05.Four.mass v ≤
      (1+((Fintype.card I:ℝ)-1)*η)*‖f‖^2 := by
  let w := ∑ i : I,v i
  let d := StaticD05.Four.mass v
  have hD : 0≤d := StaticD05.Four.mass_nonneg v
  have hN : (1:ℝ)≤Fintype.card I := by exact_mod_cast hn
  have hw : ‖w‖^2 ≤ (1+((Fintype.card I:ℝ)-1)*η)*d := by
    have h := (abs_le.mp (StaticD05.Four.sharp_gram_error η hη v hsep)).2
    change ‖w‖^2-d ≤ ((Fintype.card I:ℝ)-1)*η*d at h
    linarith
  have hIn : (⟪w,f⟫_ℂ).re=d := by
    unfold w d StaticD05.Four.mass
    rw [sum_inner,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _=>by
      rw [hex i]
      exact (norm_sq_eq_re_inner (𝕜:=ℂ) (v i)).symm
  have hC := (Complex.abs_re_le_norm (⟪w,f⟫_ℂ)).trans (norm_inner_le_norm w f)
  rw [hIn,abs_of_nonneg hD] at hC
  by_cases hz : d=0
  · change d≤_
    rw [hz]
    exact mul_nonneg (add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr hN) hη)) (sq_nonneg _)
  · have hd : 0<d := lt_of_le_of_ne hD (fun h=>hz h.symm)
    change d≤_
    apply le_of_mul_le_mul_right _ hd
    calc
      d*d=d^2 := by ring
      _≤(‖w‖*‖f‖)^2 := pow_le_pow_left₀ hD hC 2
      _≤((1+((Fintype.card I:ℝ)-1)*η)*d)*‖f‖^2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _=_ := by ring

variable {s : ℕ}

theorem axisOccupiedProject_mass_sharp (A : I→Axis s) (hu : ∀ i,dot (A i) (A i)=1)
    {ρ : ℝ} (hρ : 0≤ρ) (hpair : ∀ i j,i≠j→|dot (A i) (A j)|≤ρ)
    {d n D : ℕ} (hd : d-n≤D) (hn : D≤n) {f : P s} (hf : f.IsHomogeneous d)
    (hc : 1≤Fintype.card I) :
    (∑ i : I,‖axisOccupiedProject (A i) n f‖^2) ≤
      (1+((Fintype.card I:ℝ)-1)*eta ρ D n)*‖f‖^2 := by
  apply orthogonalExtract_mass_sharp (eta ρ D n) (eta_nonneg hρ)
    (fun i=>axisOccupiedProject (A i) n f) f _ _ hc
  · intro i j hij
    simpa only [mul_assoc] using axisOccupiedProject_overlap (hu i) (hu j) (hpair i j hij) hd hn hf hf
  · intro i
    exact axisOccupiedProject_inner_self _ (hu i) n f

end
end FQHEResearch.StaticD04
