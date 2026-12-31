import FQHEResearch.StaticD05Directions

/-! The complementary projector subtracts the mean on each side of
a cut when applied to a difference. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

variable {t : Fin 7} {d : ℕ} {f g : P 4}

theorem Deep.sub (hf : Deep t d f) (hg : Deep t d g) : Deep t d (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.mul (-1))

theorem Deep.product (hf : Deep t 1 f) (hg : Deep t d g) : Deep t (d+1) (f*g) := by
  generalize he : 1 = k at hf
  induction hf with
  | base => omega
  | zero => rw [zero_mul]; exact .zero _
  | add _ _ a b => rw [add_mul]; exact (a he).add (b he)
  | @step m a e hi _ _ =>
    have h : m = 0 := by omega
    subst m
    rw [mul_assoc]; exact .step hi (hg.mul _)

theorem internal_difference (i j : Fin 4) (h : side t i = side t j) :
    Deep t 1 (X i - X j) := by
  by_cases he : i = j
  · rw [he,sub_self]; exact .zero _
  obtain ⟨e,he'⟩ := (show ∀ i j, i ≠ j →
    ∃ e, ends e = (i,j) ∨ ends e = (j,i) by decide) i j he
  rcases he' with he' | he'
  · have hi : Inside t e := by unfold Inside; rw [he']; exact h
    simpa [line,he',JainDifferencePrime.difference] using
      Deep.step hi (Deep.base (-1))
  · have hi : Inside t e := by unfold Inside; rw [he']; exact h.symm
    simpa [line,he',JainDifferencePrime.difference] using
      Deep.step hi (Deep.base 1)

def mean (t : Fin 7) (i k : Fin 4) : ℝ := along t i k + 1/4

def sum4Int (v : Fin 4 → ℤ) := v 0 + v 1 + v 2 + v 3

theorem mean_sum (t : Fin 7) (i : Fin 4) : ∑ k, mean t i k = 1 := by
  have h : ∀ t i, sum4Int (numerator t i) = 0 := by decide
  have he : (∑ k, (numerator t i k : ℝ)) = 0 := by
    exact_mod_cast (show ∑ k, numerator t i k = 0 by
      simpa [sum4Int,Fin.sum_univ_succ,add_assoc] using h t i)
  simp [mean,along,Finset.sum_add_distrib,← Finset.sum_div,he]


def residual (t : Fin 7) (i : Fin 4) : P 4 :=
  ∑ k, C (mean t i k : ℂ) * (X i-X k)

theorem residual_order (t : Fin 7) (i : Fin 4) :
    Relative 4 1 (residual t i) ∧ Deep t 1 (residual t i) := by
  have hz : ∀ t i k, side t i ≠ side t k → numerator t i k = -3 := by decide
  unfold residual
  generalize (Finset.univ : Finset (Fin 4)) = S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨.zero _,.zero _⟩
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hr : Relative 4 1 (X i-X a) := by simpa using relative_difference_pow a i 1
    refine ⟨(hr.scale _).add ih.1,Deep.add ?_ ih.2⟩
    by_cases h : side t i = side t a
    · exact (internal_difference _ _ h).mul _
    · rw [show mean t i a = 0 by unfold mean along; rw [hz t i a h]; norm_num]
      simp only [Complex.ofReal_zero,map_zero,zero_mul]
      exact .zero _

theorem residual_eq (t : Fin 7) (i : Fin 4) :
    residual t i = X i - coordinate (along t i) - ∑ k : Fin 4, C (1/4 : ℂ) * X k := by
  unfold residual
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← map_sum,
    ← Complex.ofReal_sum,mean_sum,Complex.ofReal_one,map_one,one_mul]
  simp only [mean,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,map_add,add_mul,Finset.sum_add_distrib,coordinate,sub_add_eq_sub_sub]

end
end FQHEResearch.StaticD05.Four
