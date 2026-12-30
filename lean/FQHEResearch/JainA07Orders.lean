import FQHEResearch.JainA07Six
import FQHEResearch.JainA06Reduced

/-! Orders of all contributing derivatives, including the explicit
three labels of Eqs. (110)–(111). -/

open MvPolynomial
namespace FQHEResearch.JainA07
open JainA01LocalRieszDirection JainA02RelativeIdeal
open JainA02PhysicalAdjoint JainA02FluxBasis JainA02PhysicalHilbert
open JainA02FluxEigen JainA05RankStability.Exterior JainA06

variable {k p M : ℕ}

theorem differential_order (q : Direction k M) (a : Config k M)
    (h : coeffVector (polynomial q.v) a ≠ 0) : ∑ i, (a i).val = q.m := by
  have hp := q.peak
  have he : q.v = physicalEquiv k M (polynomial q.v) :=
    ((physicalEquiv k M).apply_symm_apply q.v).symm
  rw [he,peak_flux_iff] at hp
  exact (degree_eq_sum (configExponent a)).symm.trans
    ((congrFun Finsupp.degree_eq_weight_one _).trans ((weight_grade _).mp hp.2 h))

/-- The pair list is unchanged. The other four entries are in increasing
body order, from three to six particles. -/
theorem reduced_orders (hp : 1 ≤ p) (M : ℕ) :
    (∀ i : PairIndex p, reduced hp M (.inl i) = ⟨1, pairDirection M p i⟩) ∧
    (reduced hp M (.inr 0)).dir.m = 3*p-3 ∧
    (reduced hp M (.inr 1)).dir.m = 6*p-2 ∧
    (reduced hp M (.inr 2)).dir.m = 10*p ∧
    (reduced hp M (.inr 3)).dir.m = 15*p+3 :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩

theorem kernel_support (u v : Config k M) (r : ℕ) (h : kernel u v r ≠ 0) :
    (∀ i, (v i).val ≤ (u i).val) ∧ (∑ i, (v i).val) + r = ∑ i, (u i).val := by
  rw [kernel] at h
  split at h
  · rename_i hr
    have he (i : Fin (k+1)) : (v i).val ≤ (u i).val := by
      by_contra hn
      exact h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [orbital,if_neg hn]))
    refine ⟨he,?_⟩
    rw [← hr,gap,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.add_sub_of_le (he i))
  · contradiction

theorem six_order (hp : 1 ≤ p) (a b : Bool) (hcap : ∀ i, label16 p a b i ≤ M)
    (v : Config 5 M) (r : ℕ) (h : kernel (bounded (label16 p a b) hcap) v r ≠ 0) :
    (∑ i, (v i).val) + r = 15*p + 3 :=
  (kernel_support _ _ _ h).2.trans (label16_degree p hp a b)

theorem label_eq (p : ℕ) (a b : Bool) :
    (label16 p a b : Fin 6 → ℕ) =
      ![0,p-1,2*p+a.toNat,3*p+1-a.toNat,4*p+1+b.toNat,5*p+2-b.toNat] := by
  funext i
  cases a <;> cases b <;> fin_cases i <;> rfl

theorem six_formula (hM : 5*p+1 ≤ M) (F : P 5) :
    sixD p M F =
      Polynomial.C ((3*(p:ℂ)+1)^2) * B p M (label16 p true true) F +
      Polynomial.C (9*(p:ℂ)^3+43*(p:ℂ)^2+19*(p:ℂ)+1) * B p M (label16 p false true) F -
      Polynomial.C (4*((p:ℂ)-1)^2*(2*(p:ℂ)+1)) * B p M (label16 p false false) F := by
  rw [sixD,if_pos hM,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,ellWeight,if_true,Bool.false_eq_true,if_false,map_zero,zero_mul]
  rw [neg_mul,neg_mul,map_neg]
  ring

end FQHEResearch.JainA07
