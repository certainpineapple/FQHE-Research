import FQHEResearch.StaticD04ChartGuidingNormalized
import FQHEResearch.StaticD03LeadingSymmetry

/-! Complete complex guiding occupation basis, with the original
stabilizer multiplicity. Every coefficient has an explicit inverse,
without requiring a real restriction on physical lifts. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart MvPolynomial
noncomputable section
variable {n l d : ℕ} {ι : Type} [Fintype ι]

def complexSignedGuiding (p : ℕ) (u : ι → Word (n+1)) (x : ι → ℂ) : Wave (n+1) :=
  fun b=>∑ a,∑ σ : Equiv.Perm (Fin (n+1)),
    (x a*(exchange p σ:ℂ)) • guidingWord (u a ∘ σ) b

theorem guiding_word_read (w v : Word (n+1)) :
    StaticD03.Chart.read (guidingWord w) v=if w=v then 1 else 0 := by
  unfold StaticD03.Chart.read
  rw [guiding_word_monomial]
  by_cases hp : profile v=profile w
  · rw [if_pos hp,coeff_monomial]
    by_cases hm : powersOf w=powersOf v
    · have hw : w=v := by
        funext i
        apply Prod.ext (congrFun hp.symm i)
        rw [← powersOf_apply,← powersOf_apply v,hm]
      simp [hm,hw]
    · have hw : w≠v := fun h=>hm (congrArg powersOf h)
      simp [hm,hw]
  · have hw : w≠v := fun h=>hp (congrArg profile h.symm)
    simp [hp,hw]

theorem complex_signed_read (p : ℕ) (u : ι → Word (n+1)) (x : ι → ℂ) (w : Word (n+1)) :
    StaticD03.Chart.read (complexSignedGuiding p u x) w =
      ∑ a,∑ σ : Equiv.Perm (Fin (n+1)),
        if u a ∘ σ=w then x a*(exchange p σ:ℂ) else 0 := by
  classical
  unfold StaticD03.Chart.read complexSignedGuiding
  simp only [coeff_sum,coeff_smul,smul_eq_mul]
  refine Finset.sum_congr rfl fun a _=>?_
  refine Finset.sum_congr rfl fun σ _=>?_
  change _ * StaticD03.Chart.read (guidingWord (u a ∘ σ)) w = _
  rw [guiding_word_read]
  split_ifs <;> simp

theorem complex_signed_rep_read {u : ι → Word (n+1)} (hu : Separated l u)
    (x : ι → ℂ) (a : ι) :
    StaticD03.Chart.read (complexSignedGuiding (l+1) u x) (u a) = (repetitions (u a):ℂ)*x a := by
  classical
  rw [complex_signed_read]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · have he (σ : Equiv.Perm (Fin (n+1))) :
        (if u a∘σ=u a then x a*(exchange (l+1) σ:ℂ) else 0) =
        if u a∘σ=u a then x a else 0 := by
      split_ifs with h
      · simp [(hu a a σ h).2]
      · rfl
    simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    congr 1
    rw [repetitions,Fintype.card_subtype]
  · intro b _ hb
    exact Finset.sum_eq_zero fun σ _=>if_neg (fun h=>hb (hu b a σ h).1)

theorem guiding_read_ext {F G : Wave (n+1)} (h : ∀ w,StaticD03.Chart.read F w=StaticD03.Chart.read G w) : F=G := by
  funext b
  ext m
  let w : Word (n+1) := fun i=>(b i,m i)
  have he : profile w=b := rfl
  have hm : powersOf w=m := by ext i; simp [powersOf_apply,w]
  have H := h w
  unfold StaticD03.Chart.read at H
  rwa [he,hm] at H

end
end FQHEResearch.StaticD05.ChartBinding
