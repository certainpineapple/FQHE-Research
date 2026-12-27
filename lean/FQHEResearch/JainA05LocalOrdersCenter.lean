import FQHEResearch.JainA05LocalOrdersDegree
import FQHEResearch.JainA05LocalOrdersRaise

/-! The coefficient of a positive power of the center is read from
the derivative, which stays in U. This gives the order in the offsets
at an arbitrary center by induction on that power. -/

open MvPolynomial
namespace FQHEResearch.JainA05LocalOrders
open JainA02RelativeIdeal JainA02RelativeOrderExact JainA02CenteredCoordinates
open JainA02HighestWeightDegree JainA02SingletRelative JainA02GlobalRaise
open JainA02PhysicalH0 JainA05LocalRows

variable {q p : ℕ} {o : Fin (q+1)} {d : Fin (q+1) →₀ ℕ}

theorem anchor_coeff (f : P q) (hd : d o = 0) :
    coeff d (zeroAnchor o f) = coeff d f := by
  conv_lhs => rw [f.as_sum,map_sum,coeff_sum]
  rw [Finset.sum_eq_single d]
  · rw [zeroAnchor_monomial,if_pos hd,coeff_monomial,if_pos rfl]
  · intro u _ hu
    rw [zeroAnchor_monomial]
    split <;> simp [hu]
  · intro hn
    rw [not_mem_support_iff.mp hn]
    simp

theorem centered_zero_coeff (f : P q) (hd : d o = 0) :
    coeff d (centerMap Finset.univ o f) = coeff d f := by
  rw [← anchor_coeff (centerMap Finset.univ o f) hd,zeroAnchor_center_univ,anchor_coeff _ hd]

theorem centered_succ_coeff (f : P q) (o : Fin (q+1)) (e : Fin (q+1) →₀ ℕ) :
    coeff e (centerMap Finset.univ o (globalRaise f)) =
      ((1 + e o : ℕ) : ℂ) * coeff (Finsupp.single o 1 + e) (centerMap Finset.univ o f) := by
  have H := vector_euler_coeff {o} (centerMap Finset.univ o f) (Finsupp.single o 1 + e)
  simp only [vectorField,Finset.sum_singleton,pow_one,coeff_X_mul,subsetDegree,
    Finsupp.add_apply,Finsupp.single_eq_same] at H
  rw [center_anchor_derivative _ _ (Finset.mem_univ o)] at H
  exact H

theorem centered_U_order (hp : 1 ≤ p) (hq : 1 ≤ q) (h5 : q ≤ 4) (o : Fin (q+1))
    {f : P q} (hf : f ∈ U q p) :
    orderAtLeast (Finset.univ.erase o) (cutoff p (q+1)) (centerMap Finset.univ o f) := by
  intro d hd
  induction hm : d o generalizing d f with
  | zero =>
    rw [centered_zero_coeff _ hm] at hd
    have H := U_origin hp hq h5 hf d hd
    have h := Finset.sum_erase_add (s := Finset.univ) (f := fun i => d i) (Finset.mem_univ o)
    unfold subsetDegree at H ⊢
    dsimp only at h
    rw [hm,add_zero] at h
    rwa [h]
  | succ m ih =>
    let e := d - Finsupp.single o 1
    have hs : Finsupp.single o 1 + e = d := by
      apply add_tsub_cancel_of_le
      intro i
      by_cases hi : i = o
      · subst i; simp [hm]
      · simp [Finsupp.single_apply,Ne.symm hi]
    have he : e o = m := by simp [e,hm]
    have hne : coeff e (centerMap Finset.univ o (globalRaise f)) ≠ 0 := by
      rw [centered_succ_coeff,hs]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hd
    have H := ih (U_raise hf) e hne he
    rw [← hs,degree_add,degree_single,if_neg (Finset.not_mem_erase _ _),zero_add]
    exact H

theorem U_full_order (hp : 1 ≤ p) (hq : 1 ≤ q) (h5 : q ≤ 4)
    {f : P q} (hf : f ∈ U q p) (o : Fin (q+1)) :
    f ∈ relativeIdeal o Finset.univ (cutoff p (q+1)) :=
  order_relativeIdeal _ _ _ (centered_U_order hp hq h5 o hf)

end FQHEResearch.JainA05LocalOrders
