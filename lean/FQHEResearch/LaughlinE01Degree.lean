import FQHEResearch.LaughlinE01Order
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Fin

/-! Total degree, including the zero polynomial for a negative offset. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.Laughlin
variable {s : ℕ}

theorem double_choose (s : ℕ) : 2 * s.choose 2 = s * (s-1) := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id s, mul_comm, Finset.sum_range_id_mul_two]

theorem root_even (s r : ℕ) : root (2*r) s = s * (r * (s-1)) := by
  rw [root, mul_comm 2 r, mul_assoc, double_choose]; ring

theorem sum_indices (s : ℕ) : (∑ i : Fin s, i.val) = s.choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id, Finset.sum_range]

theorem delta_grade (s : ℕ) : (Δ s).IsHomogeneous (s.choose 2) := by
  let edges := Finset.univ.filter (fun e : Fin s × Fin s => e.1 < e.2)
  have h : ∑ _e ∈ edges, (1 : ℕ) = s.choose 2 := by
    rw [← sum_indices, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have he : Finset.univ.filter (fun i => i < j) = Finset.Iio j := by ext; simp
    rw [← Finset.sum_filter, he, Finset.sum_const, Fin.card_Iio, smul_eq_mul, mul_one]
  rw [← h]
  exact IsHomogeneous.prod edges (fun e => chargedDifference e.1 e.2) (fun _ => 1)
    (fun e _ => (isHomogeneous_X ℂ e.2).sub (isHomogeneous_X ℂ e.1))

theorem size_degree (q : Exp s) : ((idx q).degree : ℤ) = size q := by
  change (((idx q).sum (fun _ n => n) : ℕ) : ℤ) = size q
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Nat.cast_sum]
  rfl

def grade (d : ℤ) (f : P s) : P s :=
  if 0 ≤ d then homogeneousComponent d.toNat f else 0

theorem grade_coeff (d : ℤ) (f : P s) (q : Fin s →₀ ℕ) :
    coeff q (grade d f) = if (q.degree : ℤ) = d then coeff q f else 0 := by
  unfold grade
  split
  · rw [coeff_homogeneousComponent]
    split_ifs <;> first | rfl | omega
  · rw [coeff_zero, if_neg (by omega)]

theorem grade_mul {C : ℕ} (p f : P s) (hp : p.IsHomogeneous C) (d : ℤ) :
    p * grade d f = grade (C + d) (p * f) := by
  ext q
  rw [coeff_mul, grade_coeff, coeff_mul]
  by_cases hd : (q.degree : ℤ) = C + d
  · rw [if_pos hd]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases he : x.1.degree = C
    · have h := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hx)
      rw [Finsupp.degree_add] at h
      rw [grade_coeff, if_pos (by omega)]
    · rw [hp.coeff_eq_zero he, zero_mul, zero_mul]
  · rw [if_neg hd]
    apply Finset.sum_eq_zero
    intro x hx
    by_cases he : x.1.degree = C
    · have h := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hx)
      rw [Finsupp.degree_add] at h
      rw [grade_coeff, if_neg (by omega), mul_zero]
    · rw [hp.coeff_eq_zero he, zero_mul]

theorem grade_rename (d : ℤ) (f : P s) (σ : Perm (Fin s)) :
    rename σ (grade d f) = grade d (rename σ f) := by
  ext q
  obtain ⟨q, rfl⟩ := (Finsupp.equivFunOnFinite.symm : Exp s ≃ _).surjective q
  have h : ((idx (q ∘ σ)).degree : ℤ) = (idx q).degree := by
    rw [size_degree, size_degree]
    exact Equiv.sum_comp σ (fun j => (q j : ℤ))
  change coeff (idx q) _ = coeff (idx q) _
  rw [read_rename, grade_coeff, grade_coeff, read_rename, h]

end FQHEResearch.Laughlin
