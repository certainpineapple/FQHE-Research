import FQHEResearch.ChargedB06Enumeration
import FQHEResearch.JainA02HighestWeightDegree

/-! Recover the literal coefficient of the sum of chart derivatives
from the sparse B.29 row. No orbit-size normalization is needed. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02HighestWeightDegree JainA02CenteredCoordinates

variable {n f D : ℕ}

theorem derivative_coeff (v : P n) (i : Fin (n+1)) (a : Fin (n+1) →₀ ℕ) :
    coeff a (chargedPartial i v) =
      ((a i + 1 : ℕ) : ℂ) * coeff (Finsupp.single i 1 + a) v := by
  have he := vector_euler_coeff {i} v (Finsupp.single i 1 + a)
  simpa only [vectorField, Finset.sum_singleton, subsetDegree, pow_one, coeff_X_mul,
    Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_comm] using he

theorem word_increment (a : Fin n →₀ ℕ) (i : Fin n) :
    word (⇑(Finsupp.single i 1 + a : Fin n →₀ ℕ)) = term (word a) (a i) := by
  have he (j : Fin n) : orb ((Finsupp.single i 1 + a : Fin n →₀ ℕ) j) =
      orb (a j) + if i=j then 15 * orb (a j) else 0 := by
    by_cases h : i=j
    · subst j
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, if_true, orb_eq, pow_add, pow_one]
      ring
    · simp [h]
  simp only [word, term, he, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem derivative_sum {c : ℕ → ℂ} {v : P n}
    (hc : ∀ a : Fin (n+1) →₀ ℕ, coeff a v = c (word a))
    (a : Fin (n+1) →₀ ℕ) :
    coeff a (∑ i, chargedPartial i v) =
      ∑ i, ((a i + 1 : ℕ) : ℂ) * c (term (word a) (a i)) := by
  simp only [coeff_sum, derivative_coeff, hc, word_increment]

theorem grouped_derivative {c : ℕ → ℂ} {v : P n} (hn : n+1 < 16)
    (hc : ∀ a : Fin (n+1) →₀ ℕ, coeff a v = c (word a))
    (hz : ∀ k ∉ labels (n+1) f D 0, c k = 0)
    (a : Fin (n+1) →₀ ℕ) :
    coeff a (∑ i, chargedPartial i v) = translation c (word a) f := by
  rw [derivative_sum hc]
  let w := fun x => ((x+1 : ℕ) : ℂ) * c (term (word a) x)
  have hr (x : ℕ) : ((count (word a) x * (x+1) : ℕ) : ℂ) * c (term (word a) x) =
      ∑ i : Fin (n+1), if a i = x then w x else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, count_word hn, nsmul_eq_mul, Nat.cast_mul,
      mul_assoc]
  unfold translation
  simp_rw [hr]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_ite_eq, Finset.mem_range]
  split
  next => rfl
  next hi =>
    have hm : term (word a) (a i) ∉ labels (n+1) f D 0 := by
      rw [← word_increment, word_mem_labels hn]
      intro ha
      have hh := (ha.bound i).2
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hh
      omega
    rw [hz _ hm, mul_zero]

end FQHEResearch.ChargedB06
