import FQHEResearch.StaticD04ChartGuidingMetric

/-! Normalize the original signed assignment by sqrt(s!). Existing
occupation_eq handles stabilizers and separated occupations exactly. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s l : ℕ} {ι : Type} [Fintype ι]

def guidingSigned (p : ℕ) (u : ι → Word s) (x : ι → ℝ) : Wave s :=
  guidingSuperpose (assign u) (signed s p x)

def normalizedGuiding (p : ℕ) (u : ι → Word s) (x : ι → ℝ) : Wave s :=
  (1/(Real.sqrt (s.factorial:ℝ):ℂ)) • guidingSigned p u x

theorem wave_mass_scale (c : ℂ) (F : Wave s) :
    waveFischerMass (c • F)=‖c‖^2 * waveFischerMass F := by
  simp only [waveFischerMass,Pi.smul_apply,norm_smul,mul_pow,Finset.mul_sum]

theorem guiding_signed_pairing (p : ℕ) (u : ι → Word s) (x y : ι → ℝ) :
    wavePairing (guidingSigned p u x) (guidingSigned p u y) =
      (s.factorial:ℝ) * (∑ i,∑ j,x i*y j *
        StaticD03.Sphere.occupation p
          (StaticD03.Sphere.overlap (fun o=>normSq o 0)) (u i) (u j)) := by
  classical
  rw [guidingSigned,guidingSigned,guiding_superpose_pairing]
  simp only [Fintype.sum_prod_type,assign,signed]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  unfold StaticD03.Sphere.occupation
  rw [Fintype.card_perm,Fintype.card_fin]
  have hn : (s.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show (s.factorial:ℝ)*(x i*y j*
      ((∑ σ : Equiv.Perm (Fin s),∑ τ : Equiv.Perm (Fin s),
        StaticD03.Sphere.character p σ * StaticD03.Sphere.character p τ *
          StaticD03.Sphere.overlap (fun o=>normSq o 0) (u i ∘ σ) (u j ∘ τ)) /
          s.factorial)) =
      x i*y j*(∑ σ : Equiv.Perm (Fin s),∑ τ : Equiv.Perm (Fin s),
        StaticD03.Sphere.character p σ * StaticD03.Sphere.character p τ *
          StaticD03.Sphere.overlap (fun o=>normSq o 0) (u i ∘ σ) (u j ∘ τ)) by
      field_simp]
  simp only [Finset.mul_sum,StaticD03.Sphere.character,exchange]
  refine Finset.sum_congr rfl fun σ _=>?_
  refine Finset.sum_congr rfl fun τ _=>?_
  ring

theorem overlap_invariant (g : Orb → ℝ) :
    StaticD03.Sphere.invariant (StaticD03.Sphere.overlap g :
       Word s → Word s → ℝ) := by
  intro x y σ
  simp only [StaticD03.Sphere.overlap_eq]
  by_cases h : x=y
  · subst y
    simp only [if_pos rfl]
    exact Equiv.prod_comp σ (fun i=>g (x i))
  · have hn : x∘σ≠y∘σ := by
      intro he
      apply h
      funext i
      have hi := congrFun he (σ.symm i)
      simpa using hi
    simp [hn,h]

theorem normalized_guiding_mass [DecidableEq ι] {u : ι → Word s}
    (hu : Separated l u) (x : ι → ℝ) :
    waveFischerMass (normalizedGuiding (l+1) u x) =
      ∑ i,metric (u i) 0 * (x i)^2 := by
  unfold normalizedGuiding
  rw [wave_mass_scale,← wave_pairing_self,guiding_signed_pairing]
  have hn : 0 < (s.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hs : ‖(1/(Real.sqrt (s.factorial:ℝ):ℂ))‖^2 = 1/(s.factorial:ℝ) := by
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),div_pow,one_pow,Real.sq_sqrt hn.le]
  rw [hs,← mul_assoc,div_mul_cancel₀ _ hn.ne',one_mul]
  refine Finset.sum_congr rfl fun i _=>?_
  have he (j : ι) : StaticD03.Sphere.occupation (l+1)
      (StaticD03.Sphere.overlap (fun o=>normSq o 0)) (u i) (u j) =
      if i=j then metric (u i) 0 else 0 := by
    rw [StaticD03.Sphere.occupation_eq _ (overlap_invariant _)]
    exact StaticD03.Sphere.metric_sum u hu 0 i j
  simp only [he,mul_ite,mul_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
    ring
  · intro j _ hj
    simp [Ne.symm hj]

end
end FQHEResearch.StaticD05.ChartBinding
