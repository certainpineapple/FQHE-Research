import FQHEResearch.ChargedF06Projected
import FQHEResearch.JainA06Column
import FQHEResearch.JainA05LocalRestriction
import FQHEResearch.JainA05LocalEquality

/-! Paper IV, P.24. In the first three sizes one can use the
three-, four- and five-particle columns of Paper I. Their proper cuts
obey every local row constraint and their total degrees are forbidden. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA02RelativeIdeal JainA02PhysicalH0 JainA02OriginalEq13
open JainA05RankStability.Exterior JainA05LocalRows JainA05LocalRestriction
open JainA05LocalEquality JainA05LocalOrders JainA06

variable {k u r p : ℕ}

theorem proper_U (hp : 1 ≤ p) (hr : 1 ≤ r) (hu : r ≤ 4)
    {F : P (r+1)} (hb : Before p F) (g : Split (r+1) 0 r) (d : Exp 0) :
    coefficient g d F ∈ U r p := by
  rw [U_eq_K r p hp hr hu]
  refine ⟨coefficient_statistics g d hb.stats,?_⟩
  intro S hS o ho
  obtain ⟨hs,h5⟩ := (Finset.mem_filter.mp hS).2
  have hc : (S.image (inIdx g)).card = S.card :=
    Finset.card_image_of_injective _ (inIdx_inj g)
  have hl : S.card ≤ r+1 := by simpa using S.card_le_univ
  have h := hb.proper (S.image (inIdx g)) (by omega) (by omega) (by omega)
    (inIdx g o) (Finset.mem_image_of_mem _ ho)
  rw [hc] at h
  exact coefficient_relative g d h

theorem column_out (hp : 1 ≤ p) (hl : 2 ≤ r) (hu : r ≤ 4) :
    column p r ∉ U r p := by
  obtain ⟨hn,_,_,hg,hc⟩ := column_spec hp hl hu
  obtain ⟨a,ha⟩ := exists_coeff_ne_zero hn
  intro h
  have hd : a.degree = deficit p r := (congrFun Finsupp.degree_eq_weight_one a).trans (hg ha)
  rw [degree_eq_sum] at hd
  exact (not_le_of_gt hc) ((U_origin hp (by omega) hu h a ha).trans hd.le)

theorem column_order (e : Split (N k) u (r+1)) (hp : 1 ≤ p)
    (hl : 1 ≤ r) (hu : r ≤ 3) (hn : (p+1)*(r+2)+2 ≤ k+3)
    (h5 : r = 3 → 4*p+11 ≤ k+3) :
    IsLeast (orders p (flux k p) (projected e p)) (r+2) := by
  have ht : 2 ≤ r+1 := by omega
  have ha : r+1 ≤ 4 := by omega
  obtain ⟨_,hb,_,hg,_⟩ := column_spec hp ht ha
  have hf : 5*p+1 ≤ flux k p := by
    have := Nat.mul_le_mul_left p (show 5 ≤ 2*(k+3)-1 by omega)
    unfold flux
    omega
  have hm : bottomFlux p (r+1) ≤ flux k p := by
    unfold bottomFlux
    split_ifs <;> omega
  refine projected_minimum e hp ?_ ?_ (column_bound hp ht ha hm) hb.stats hg
    (column_out hp ht ha) (proper_U hp hl (by omega) hb)
  · rw [show r+2 = r+1+1 by omega,Nat.mul_succ] at hn
    omega
  · interval_cases r <;> norm_num [deficit,Nat.choose] at hn h5 ⊢ <;> omega

end FQHEResearch.OrderJump
