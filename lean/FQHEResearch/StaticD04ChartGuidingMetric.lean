import FQHEResearch.StaticD04ChartGuidingWord
import FQHEResearch.StaticD03TensorSum
import FQHEResearch.StaticD05ActualRowUniform

/-! Literal Fock-word metric, including repeated bosonic occupations.
No identification of normalized chart and oscillator coefficients is assumed. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

theorem guiding_word_monomial (w : Word s) (b : Pattern s) :
    guidingWord w b =
      if b=profile w then monomial (powersOf w) 1 else 0 := by
  classical
  by_cases h : b=profile w
  · subst b
    rw [if_pos rfl]
    unfold guidingWord mixedWord
    simp [mixedAtom,guidingAtom,profile]
    rw [← prod_X_pow_eq_monomial]
    symm
    refine (Finset.prod_subset (Finset.subset_univ _) ?_).trans ?_
    · intro i _ hi
      rw [show powersOf w i=0 from not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr hi),pow_zero]
    · exact Finset.prod_congr rfl fun i _ => by rw [powersOf_apply]
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    unfold guidingWord mixedWord
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [mixedAtom,guidingAtom,show b i ≠ (w i).1 from hi]

def wavePairing (F G : Wave s) : ℝ := ∑ b, (⟪F b,G b⟫_ℂ).re

theorem wave_pairing_self (F : Wave s) :
    wavePairing F F=waveFischerMass F := by
  unfold wavePairing waveFischerMass
  exact Finset.sum_congr rfl fun b _ => (norm_sq_eq_re_inner (𝕜:=ℂ) (F b)).symm

theorem guiding_word_pairing (w v : Word s) :
    wavePairing (guidingWord w) (guidingWord v) =
      StaticD03.Sphere.overlap (fun o=>normSq o 0) w v := by
  classical
  rw [StaticD03.Sphere.overlap_eq]
  unfold wavePairing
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
        have H : (∏ i : Fin s, ((w i).2.factorial:ℂ)) = Complex.ofReal (∏ i : Fin s, ((w i).2.factorial:ℝ)) := by
          push_cast <;> rfl
        rw [H,Complex.ofReal_re]
      · have hv : w≠v := fun he=>hm (by rw [he])
        simp [hm,hv]
    · have hv : w≠v := fun he=>hp (congrArg profile he)
      simp [guiding_word_monomial,hp,hv]
  · intro b _ hb
    rw [guiding_word_monomial,if_neg hb,inner_zero_left,Complex.zero_re]

variable {ι : Type} [Fintype ι]

def guidingSuperpose (u : ι → Word s) (x : ι → ℝ) : Wave s :=
  fun b=>∑ i, (x i:ℂ) • guidingWord (u i) b

theorem guiding_superpose_pairing (u v : ι → Word s) (x y : ι → ℝ) :
    wavePairing (guidingSuperpose u x) (guidingSuperpose v y) =
      ∑ i,∑ j,x i*y j*StaticD03.Sphere.overlap (fun o=>normSq o 0) (u i) (v j) := by
  classical
  unfold wavePairing guidingSuperpose
  simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul,Complex.re_sum,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [Finset.sum_comm]
  have he : (∑ j : ι,∑ b : Pattern s,∑ i : ι,
      y j*(x i*(⟪guidingWord (u i) b,guidingWord (v j) b⟫_ℂ).re)) =
      ∑ j : ι,∑ i : ι,∑ b : Pattern s,
      y j*(x i*(⟪guidingWord (u i) b,guidingWord (v j) b⟫_ℂ).re) := by
    exact Finset.sum_congr rfl fun j _=>Finset.sum_comm
  rw [he,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>?_
  refine Finset.sum_congr rfl fun j _=>?_
  rw [← guiding_word_pairing, wavePairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _=>?_
  ring

end
end FQHEResearch.StaticD05.ChartBinding
