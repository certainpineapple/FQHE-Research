import FQHEResearch.StaticD04ChartJointFixedLow

/-! Converse fixed product constraint: high spectator orbitals vanish
on the all-low pattern; each remaining column has prescribed left
input. Thus no further restriction on high coordinate amplitudes. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart MvPolynomial
noncomputable section
variable {a b s l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]

theorem normalized_basis_high_zero (p : ℕ) (u : ι → Word (a+1))
    (j : ι) (hj : j∉StaticD03.Chart.lowest u) :
    normalizedBasis p u j (fun _=>false)=0 := by
  unfold normalizedBasis normalizedGuiding guidingSigned guidingSuperpose
  rw [Pi.smul_apply]
  apply smul_eq_zero.mpr
  right
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro σ _
  by_cases h : i=j
  · subst i
    have hz : guidingWord (assign u (j,σ)) (fun _=>false)=0 := by
      rw [guiding_word_monomial,if_neg]
      intro he
      apply hj
      intro k
      have H := congrFun he (σ.symm k)
      simpa [profile,assign] using H.symm
    rw [hz,smul_zero]
  · simp [signed,h]

theorem normalized_fixed_low_converse {f : P (a+1)} (A : Sector l d f ι)
    (x : ι → ℂ) (hx : ∀ i∈StaticD03.Chart.lowest A.words,x i=(A.input i:ℂ)) :
    normalizedComplexGuiding (l+1) A.words x (fun _=>false)=
      localNormFactor (a+1) • f := by
  unfold normalizedComplexGuiding
  rw [Pi.smul_apply,complex_signed_fixed_low_converse A _ hx]
  rfl

theorem joint_fixed_low_sufficient {f : P (a+1)} {g : P (b+1)}
    (A : Sector l d f ι) (B : Sector l e g κ)
    (r : Fin (a+1) ⊕ Fin (b+1) ≃ Fin s) (z : ι → κ → ℂ)
    (H : z∈StaticD04.ChartBinding.bothComplex A.localBlock.low B.localBlock.low A.input B.input) :
    normalizedJointChart r (l+1) A.words B.words z (fun _=>false)=jointBare A B r := by
  classical
  unfold normalizedJointChart jointBare
  simp only [Finset.sum_apply,clusterTensorLift,Function.comp_def]
  have ht (j : κ) :
      rename (clusterLeft r) (normalizedComplexGuiding (l+1) A.words (fun i=>z i j) (fun _=>false)) *
        rename (clusterRight r) (normalizedBasis (l+1) B.words j (fun _=>false)) =
      rename (clusterLeft r) (localNormFactor (a+1) • f) *
        rename (clusterRight r) ((B.input j:ℂ) • normalizedBasis (l+1) B.words j (fun _=>false)) := by
    by_cases hj : j∈StaticD03.Chart.lowest B.words
    · have he : normalizedComplexGuiding (l+1) A.words (fun i=>z i j) (fun _=>false) =
          localNormFactor (a+1) • ((B.input j:ℂ) • f) := by
        have hx (i : ι) (hi : i∈StaticD03.Chart.lowest A.words) :
            z i j=(B.input j:ℂ)*(A.input i:ℂ) := by
          rw [H i hi j hj]
          push_cast
          ring
        -- Fixed-low readout only sees amplitudes in the low chart words.
        have hcol : complexSignedGuiding (l+1) A.words (fun i=>z i j) (fun _=>false) =
            complexSignedGuiding (l+1) A.words (fun i=>(B.input j:ℂ)*(A.input i:ℂ)) (fun _=>false) := by
          unfold complexSignedGuiding
          refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun σ _=>?_
          by_cases hi : i∈StaticD03.Chart.lowest A.words
          · simpa only [hx i hi]
          · have hz : guidingWord (A.words i ∘ σ) (fun _=>false)=0 := by
              rw [guiding_word_monomial,if_neg]
              intro he
              apply hi
              intro k
              simpa [profile] using (congrFun he (σ.symm k)).symm
            rw [hz,smul_zero,smul_zero]
        unfold normalizedComplexGuiding
        rw [Pi.smul_apply,hcol,complex_signed_scale,Pi.smul_apply,
          complex_signed_fixed_low_converse A _ (fun _ _=>rfl)]
        rfl
      rw [he]
      simp only [map_smul,smul_mul_assoc,mul_smul_comm]
      exact smul_comm _ _ _
    · rw [normalized_basis_high_zero _ _ _ hj,smul_zero,map_zero,mul_zero,mul_zero]
  simp only [ht,← Finset.mul_sum,← map_sum]
  have he := congrFun (normalized_complex_basis_sum (l+1) B.words (fun j=>(B.input j:ℂ))) (fun _=>false)
  rw [normalized_fixed_low_converse B _ (fun _ _=>rfl)] at he
  simp only [Finset.sum_apply,Pi.smul_apply] at he
  rw [← he]

end
end FQHEResearch.StaticD05.ChartBinding
