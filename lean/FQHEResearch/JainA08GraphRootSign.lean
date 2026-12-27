import Mathlib.Algebra.BigOperators.Intervals
import FQHEResearch.JainA08GraphRootInflow
import FQHEResearch.JainA08GraphRootZero

/-! Same-row edges have even weight. Thus only the total incoming
power at B vertices matters for the sign of the initial coefficient. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph

variable {h r m : ℕ}

theorem incoming_sign (q : Vertex h r → Fin m) :
    (-1:ℂ)^negatives q = (-1:ℂ)^(∑ b, incoming q (.inr b)) := by
  rw [negatives,Finset.sum_comm,Fintype.sum_sum_type]
  have h₁ (a : Row h r) : (-1:ℂ)^(∑ u, if q u < q (.inl a) then wt u (.inl a) else 0) = 1 := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_eq_one
    rintro (b|b) _
    all_goals simp only [wt]; split_ifs <;> norm_num
  have h₂ (a : Row h r) : (-1:ℂ)^(∑ u, if q u < q (.inr a) then wt u (.inr a) else 0) =
      (-1:ℂ)^incoming q (.inr a) := by
    rw [incoming,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    rintro (b|b) _
    all_goals simp only [wt, Nat.add_zero]
    all_goals split_ifs <;> norm_num
  rw [pow_add,← Finset.prod_pow_eq_pow_sum,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  simp only [h₁,h₂,Finset.prod_const_one,one_mul]

theorem negative_count (r : ℕ) :
    (∑ b : Row 1 r, incoming site (.inr b)) =
      r.choose 2 + 2 * (4+4*r + r.choose 2) := by
  simp only [site_incoming,Fintype.sum_sum_type,Finset.univ_unique,Finset.sum_singleton,
    occupation,Finset.sum_add_distrib,← Finset.mul_sum]
  have he : ∑ j : Fin r, j.val = r.choose 2 := by
    simpa only [Finset.sum_range_id, Nat.choose_two_right, id] using Fin.sum_univ_eq_sum_range (fun j => j) r
  simp [he]
  omega

theorem canonical_one (r : ℕ) :
    coeff (packed r) (identified (Equiv.refl (Vertex 1 r))) = (-1:ℂ)^r.choose 2 := by
  have he : inflow (@site r) = Finsupp.equivFunOnFinite.symm occupation := by
    ext v
    exact site_incoming v
  change coeff (packed r) (raw fun v => X (site v)) = _
  rw [packed,← he,raw_initial _ site_zero,incoming_sign,negative_count,pow_add,
    pow_mul,neg_one_sq,one_pow,mul_one]

end FQHEResearch.JainA08Graph
