import FQHEResearch.StaticD04ChartComplexBasisSpan
import FQHEResearch.StaticD03Sector

/-! Prescribed LLL input of the original chart sector is exactly
the guiding all-low bit component. Higher LL amplitudes do not
enter this condition. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart MvPolynomial
noncomputable section
variable {n l d : ℕ} {ι : Type} [Fintype ι]
variable {u : ι → Word (n+1)}

theorem guiding_word_low (w : Word (n+1)) (hw : ∀ i,(w i).1=false) :
    guidingWord w=productWave w := by
  funext b
  unfold guidingWord mixedWord productWave
  refine Finset.prod_congr rfl fun i _=>?_
  cases hb : b i <;>
    simp [mixedAtom,guidingAtom,atom,scalar,c,top,side,powers,StaticD03.Chart.coeff,hw i,hb]

theorem guiding_signed_low_input {f : P (n+1)} (A : Sector l d f ι) :
    guidingSigned (l+1) A.words A.input=StaticD03.Plane.pure f := by
  classical
  rw [← A.polynomial]
  funext b
  unfold guidingSigned guidingSuperpose wave superpose
  refine Finset.sum_congr rfl fun i _=>?_
  by_cases hi : A.input i.1=0
  · simp [signed,hi,scalar]
  · have hl : i.1∈StaticD03.Chart.lowest A.words := by
      by_contra hc
      exact hi (A.low _ hc)
    have hw : ∀ j,(assign A.words i j).1=false :=
      fun j=>hl (i.2 j)
    rw [guiding_word_low _ hw]
    rw [← C_mul']
    rfl

private theorem chart_lowest_profile (w : Word (n+1)) :
    profile w=(fun _=>false) ↔ ∀ i,(w i).1=false := by
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i; exact h i

theorem complex_signed_fixed_low {f : P (n+1)} (A : Sector l d f ι)
    (x : ι → ℂ) (H : complexSignedGuiding (l+1) A.words x (fun _=>false)=f) :
    ∀ i∈StaticD03.Chart.lowest A.words,x i=(A.input i:ℂ) := by
  intro i hi
  have hr := complex_signed_rep_read A.basis.separated x i
  have he := (chart_lowest_profile (A.words i)).2 hi
  have hA : guidingSigned (l+1) A.words A.input (fun _=>false)=f := by
    simpa [StaticD03.Plane.pure] using congrFun (guiding_signed_low_input A) (fun _=>false)
  have hx (b : Pattern (n+1)) :
      guidingSigned (l+1) A.words A.input b =
      complexSignedGuiding (l+1) A.words (fun a=>(A.input a:ℂ)) b := by
    simp only [guidingSigned,guidingSuperpose,Fintype.sum_prod_type,
      complexSignedGuiding,signed,Complex.ofReal_mul]
    rfl
  have hAr := complex_signed_rep_read A.basis.separated (fun a=>(A.input a:ℂ)) i
  unfold StaticD03.Chart.read at hr hAr
  rw [he,H] at hr
  rw [he,← hx, hA] at hAr
  have hn : (repetitions (A.words i):ℂ)≠0 :=
    Nat.cast_ne_zero.mpr (repetitions_pos _).ne'
  exact mul_left_cancel₀ hn (hr.symm.trans hAr)

theorem complex_signed_fixed_low_converse {f : P (n+1)} (A : Sector l d f ι)
    (x : ι → ℂ) (H : ∀ i∈StaticD03.Chart.lowest A.words,x i=(A.input i:ℂ)) :
    complexSignedGuiding (l+1) A.words x (fun _=>false)=f := by
  have hA : guidingSigned (l+1) A.words A.input (fun _=>false)=f := by
    simpa [StaticD03.Plane.pure] using congrFun (guiding_signed_low_input A) (fun _=>false)
  calc
    _ = guidingSigned (l+1) A.words A.input (fun _=>false) := by
      unfold complexSignedGuiding guidingSigned guidingSuperpose
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun σ _=>?_
      by_cases hi : i∈StaticD03.Chart.lowest A.words
      · rw [H i hi]
        simp [assign,signed]
      · have hzero : guidingWord (A.words i ∘ σ) (fun _=>false)=0 := by
          rw [guiding_word_monomial,if_neg]
          intro he
          apply hi
          intro r
          have hv := congrFun he (σ.symm r)
          simpa [profile] using hv.symm
        simp [assign,hzero]

    _ = f := hA

end
end FQHEResearch.StaticD05.ChartBinding
