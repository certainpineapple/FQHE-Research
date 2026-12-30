import FQHEResearch.JainA02DegreeBudget
import FQHEResearch.JainPrimePowersProduct
import FQHEResearch.JainA02FluxBasis

/-! A single common denominator for the entire family of marked
states. Distinct coordinate roots give distinct prime factors. -/

open MvPolynomial Finset
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainDifferencePrime JainPrimePowersProduct

variable {q : ℕ}

noncomputable def denom (q : ℕ) (S : Finset ℂ) : P q :=
  ∏ i, ∏ z ∈ S, (X i - C z)

theorem linear_prime (i : Fin (q+1)) (z : ℂ) : Prime (X i - C z : P q) := by
  apply prime_of_map_prime (splitAt i)
  have he : splitAt i (X i - C z) = Polynomial.X - Polynomial.C (C z) := by
    change finSuccEquiv ℂ q (rename (Equiv.swap 0 i) (X i - C z)) = _
    simp [finSuccEquiv_X_zero]
    exact (finSuccEquiv ℂ q).commutes z
  rw [he]
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ _
  letI : IsDomain (MvPolynomial (Fin q) ℂ) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  exact Polynomial.prime_X_sub_C _

theorem linear_distinct (a b : Fin (q+1) × ℂ) (h : a ≠ b) :
    ¬ (X a.1 - C a.2 : P q) ∣ X b.1 - C b.2 := by
  obtain ⟨i,z⟩ := a
  obtain ⟨j,w⟩ := b
  rintro ⟨g,hg⟩
  let x : Fin (q+1) → ℂ := fun k => if k = i then z else w+1
  have he := congrArg (eval x) hg
  simp only [map_sub,map_mul,eval_X,eval_C,x,ite_true,sub_self,zero_mul] at he
  by_cases hji : j = i
  · rw [if_pos hji,sub_eq_zero] at he
    exact h (Prod.ext hji.symm he)
  · rw [if_neg hji] at he
    simp at he

theorem denom_dvd (S : Finset ℂ) {f : P q} (h : ∀ z ∈ S, ∀ i, X i - C z ∣ f) :
    denom q S ∣ f := by
  classical
  letI : NoZeroDivisors (P q) := finiteMvPolynomial_noZeroDivisors ℂ _
  letI : IsDomain (P q) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  simpa only [denom,prod_product,pow_one] using independent_prime_powers_product
    ((univ : Finset (Fin (q+1))) ×ˢ S) (fun a => X a.1 - C a.2) 1 f
    (fun a _ => linear_prime _ _) (fun a _ b _ => linear_distinct a b)
    (fun a ha => by rw [pow_one]; exact h _ (mem_product.mp ha).2 _)

theorem denom_sym (S : Finset ℂ) (σ : Equiv.Perm (Fin (q+1))) :
    rename σ (denom q S) = denom q S := by
  simp only [denom,map_prod,map_sub,rename_X,rename_C]
  exact Equiv.prod_comp σ (fun i => ∏ z ∈ S, (X i - C z))

theorem denom_const {S : Finset ℂ} (hs : 0 ∉ S) : eval 0 (denom q S) ≠ 0 := by
  rw [denom,map_prod]
  apply prod_ne_zero_iff.mpr
  intro i _
  rw [map_prod]
  apply prod_ne_zero_iff.mpr
  intro z hz
  rw [map_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr (show (0:ℂ) ≠ z by rintro rfl; contradiction)

end FQHEResearch.ChargedC01
