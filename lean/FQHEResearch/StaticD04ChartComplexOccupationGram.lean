import FQHEResearch.StaticD04ChartJointFullTensorReconstruct
import FQHEResearch.StaticD04ChartGuidingNormalized

/-! The full complex inner product of the real signed occupation
basis is exactly its real diagonal chart metric. No off-diagonal
imaginary inner product can survive. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD04 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s l : ℕ} {ι : Type} [Fintype ι]

def complexWavePairing (F G : Wave s) : ℂ := ∑ b,⟪F b,G b⟫_ℂ

theorem guiding_word_complex_pairing (w v : Word s) :
    complexWavePairing (guidingWord w) (guidingWord v) =
      (StaticD03.Sphere.overlap (fun o=>normSq o 0) w v:ℂ) := by
  classical
  rw [StaticD03.Sphere.overlap_eq]
  unfold complexWavePairing
  rw [Finset.sum_eq_single_of_mem (profile w) (Finset.mem_univ _)]
  · by_cases hp : profile w=profile v
    · rw [guiding_word_monomial,guiding_word_monomial,if_pos rfl,if_pos hp,
        StaticD04.inner_monomial,coeff_monomial]
      by_cases hm : powersOf v=powersOf w
      · have hv : w=v := by
          funext i
          apply Prod.ext (congrFun hp i)
          rw [← powersOf_apply,← powersOf_apply v,hm]
        rw [if_pos hm,if_pos hv]
        simp [StaticD04.mass,powersOf_apply,normSq_zero]
      · have hv : w≠v := fun he=>hm (by rw [he])
        simp [hm,hv]
    · have hv : w≠v := fun he=>hp (congrArg profile he)
      simp [guiding_word_monomial,hp,hv]
  · intro b _ hb
    rw [guiding_word_monomial,if_neg hb,inner_zero_left]

theorem guiding_superpose_complex_pairing (u v : ι → Word s) (x y : ι → ℝ) :
    complexWavePairing (guidingSuperpose u x) (guidingSuperpose v y) =
      (wavePairing (guidingSuperpose u x) (guidingSuperpose v y):ℂ) := by
  have he : complexWavePairing (guidingSuperpose u x) (guidingSuperpose v y) =
      ∑ i,∑ j,(x i*y j*StaticD03.Sphere.overlap (fun o=>normSq o 0) (u i) (v j):ℝ) := by
    unfold complexWavePairing guidingSuperpose
    simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsum : (∑ j : ι,∑ b : Pattern s,∑ i : ι,
      (y j:ℂ)*((x i:ℂ)*⟪guidingWord (u i) b,guidingWord (v j) b⟫_ℂ)) =
      ∑ j : ι,∑ i : ι,∑ b : Pattern s,
      (y j:ℂ)*((x i:ℂ)*⟪guidingWord (u i) b,guidingWord (v j) b⟫_ℂ) := by
      exact Finset.sum_congr rfl fun j _=>Finset.sum_comm
    rw [hsum]
    conv_lhs => rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun i _=>?_
    refine Finset.sum_congr rfl fun j _=>?_
    rw [← guiding_word_complex_pairing]
    push_cast
    unfold complexWavePairing
    calc
      (∑ b : Pattern s,(y j:ℂ)*((x i:ℂ)*⟪guidingWord (u i) b,guidingWord (v j) b⟫_ℂ)) =
          ∑ b : Pattern s,((x i:ℂ)*(y j:ℂ))*⟪guidingWord (u i) b,guidingWord (v j) b⟫_ℂ := by
        refine Finset.sum_congr rfl fun b _=>?_
        ring
      _ = _ := by rw [← Finset.mul_sum]
  exact he.trans (congrArg Complex.ofReal (guiding_superpose_pairing u v x y).symm)

theorem complex_wave_pairing_scale (c d : ℂ) (F G : Wave s) :
    complexWavePairing (c • F) (d • G) = star c*d*complexWavePairing F G := by
  simp only [complexWavePairing,Pi.smul_apply,inner_smul_left,inner_smul_right,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  change d * (star c * ⟪F b,G b⟫_ℂ) = star c*d*⟪F b,G b⟫_ℂ
  ring

theorem normalized_guiding_complex_pairing [DecidableEq ι] {u : ι → Word s}
    (hu : Separated l u) (x y : ι → ℝ) :
    complexWavePairing (normalizedGuiding (l+1) u x) (normalizedGuiding (l+1) u y) =
      (∑ i,metric (u i) 0*x i*y i:ℝ) := by
  unfold normalizedGuiding
  rw [complex_wave_pairing_scale]
  unfold guidingSigned
  rw [guiding_superpose_complex_pairing]
  change _ * _ * (wavePairing (guidingSigned (l+1) u x) (guidingSigned (l+1) u y):ℂ) = _
  rw [guiding_signed_pairing]
  have hn : (s.factorial:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hs : (Real.sqrt (s.factorial:ℝ):ℂ)^2 = (s.factorial:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  simp only [star_div₀,star_one,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,
    Complex.ofReal_natCast]
  rw [← mul_assoc,← pow_two,div_pow,one_pow,hs,div_mul_cancel₀ _ hn,one_mul]
  apply congrArg Complex.ofReal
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
  · intro j _ hj; simp [Ne.symm hj]

end
end FQHEResearch.StaticD05.ChartBinding
