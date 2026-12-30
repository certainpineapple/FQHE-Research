import FQHEResearch.StaticD02SliceZero
import FQHEResearch.StaticD02Divide

/-! Coincidence on each holomorphic component implies whole-determinant division. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

theorem weight_independent (t : Fin 2 → ℂ)
    (h : ∀ x : ℂ, ∑ b, t b * weight x b = 0) : ∀ b, t b = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  simp [weight, Fin.sum_univ_two] at h₀ h₁
  intro b
  fin_cases b
  · exact h₀
  · simpa [h₀] using h₁

theorem eval_vanish {M : ℕ} (hM : 0 < M) (T : Table n m)
    (hT : T ∈ sector (p+1) n m) (hv : CleanZero (p+1) M T)
    (e : Pair n) (z : Fin n → ℂ) (hz : MvPolynomial.eval z (rest e) ≠ 0)
    (β : Color n) : MvPolynomial.eval (z ∘ collapse e) (component T β) = 0 := by
  let I := β e.val.1
  let J := β e.val.2
  let F (γ : Color n) := if γ e.val.1 = I ∧ γ e.val.2 = J then
    MvPolynomial.eval (z ∘ collapse e) (component T γ) else 0
  have h (y : Fin n → ℂ) : ∑ γ, F γ * ∏ i, weight (y i) (γ i) = 0 := by
    rw [← mul_zero (weight (y e.val.1) I * weight (y e.val.2) J),
      ← entries_vanish hM T hT hv e z y hz I J, entry, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    unfold F
    split_ifs with he
    · rw [prod_pair _ e, he.1, he.2, slice]
      ring
    · rw [zero_mul, mul_zero]
  have ht := tensor_independent weight weight_independent n F h β
  simpa only [F, I, J, and_self, if_true] using ht

theorem collapse_vanish {M : ℕ} (hM : 0 < M) (T : Table n m)
    (hT : T ∈ sector (p+1) n m) (hv : CleanZero (p+1) M T)
    (β : Color n) (e : Pair n) :
    MvPolynomial.rename (collapse e) (component T β) = 0 := by
  letI : NoZeroDivisors (Poly n) := finiteMvPolynomial_noZeroDivisors ℂ n
  apply (mul_eq_zero.mp (show rest e * MvPolynomial.rename (collapse e)
      (component T β) = 0 from ?_)).resolve_left (rest_ne e)
  apply chargedMv_eval_zero
  intro z
  rw [map_mul, MvPolynomial.eval_rename]
  by_cases hz : MvPolynomial.eval z (rest e) = 0
  · rw [hz, zero_mul]
  · rw [eval_vanish hM T hT hv e z hz β, mul_zero]

theorem extract_J {M : ℕ} (hM : 0 < M) (T : Table (q+1) (q+m))
    (hT : T ∈ sector (p+1) (q+1) (q+m)) (hv : CleanZero (p+1) M T) :
    ∃ U : Table (q+1) m, J q m U = T :=
  divide_J T fun β i j hij => collapse_vanish hM T hT hv β ⟨(i,j),hij⟩

end
end FQHEResearch.StaticD02
