import FQHEResearch.JainA09First
import FQHEResearch.ChargedB06Dressing

/-! Paper I, §28. Remove the single fermionic Vandermonde at
flux twelve. Its degree is fifteen and its orbital cost is five.
The remaining symmetric equations are those of Paper III, B.29. -/

open MvPolynomial
namespace FQHEResearch.JainA09Residual
open FQHEResearch
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalDelta
open JainA02GlobalRaise JainA02HighestWeightDegree JainA02FluxOperators
open JainA05LocalKernel JainA05RankStability.Exterior JainA09Profile JainA09Width
open JainA06 ChargedB06

variable {d : ℕ} {Q f : P 5}

theorem residual_order (hr : Residual Q) (hc : Q ∈ FluxSpace 5 7)
    (a : Fin 6 →₀ ℕ) (ha : coeff a Q ≠ 0) (h : 18 ≤ ∑ i, a i)
    (s : Finset (Fin 6)) (hs : s.Nonempty) : lower s.card ≤ ∑ i ∈ s, a i := by
  obtain ⟨o,ho⟩ := hs
  let g : FluxSpace 5 7 := ⟨Q,hc⟩
  have hl := Finset.card_le_univ s
  rw [Fintype.card_fin] at hl
  by_cases he : s.card = 6
  · have hh := Finset.eq_of_subset_of_card_le (Finset.subset_univ s) (by simp [he])
    rw [he,hh]
    exact h
  by_cases h3 : s.card = 3
  · rw [h3]
    exact (relative_band ho g (hr.cluster3 s o h3 ho) a ha).1
  by_cases h4 : s.card = 4
  · rw [h4]
    exact (relative_band ho g (hr.cluster4 s o h4 ho) a ha).1
  by_cases h5 : s.card = 5
  · rw [h5]
    exact (relative_band ho g (hr.cluster5 s o h5 ho) a ha).1
  have hz : lower s.card = 0 := by
    have hb : s.card ≤ 2 := by omega
    generalize s.card = j at hb ⊢
    interval_cases j <;> rfl
  rw [hz]
  exact Nat.zero_le _

set_option maxHeartbeats 400000 in
theorem remove_delta (hd : 18 ≤ d) (hf : f ∈ profile 5 2 (15+d))
    (hc : f ∈ FluxSpace 5 12) (hn : f ≠ 0) :
    ∃ v, Leading 7 d v ∧ dress 5 2 v = f := by
  obtain ⟨v,he,hv⟩ := K_division (by decide : 1 ≤ 2) hf.2
  have hne : v ≠ 0 := by
    intro h
    rw [he,h,mul_zero] at hn
    exact hn rfl
  have hcap : v ∈ FluxSpace 5 7 := by
    intro i
    have ht := hc i
    rw [quotient_degree he hne] at ht
    omega
  have hh : IsHomogeneous f (15+d) := hf.1.1
  rw [he] at hh hn
  obtain ⟨m,hm,hg⟩ := homogeneous_division hh hn (Delta_grade 5 (2-1))
  have heq : m = d := by norm_num [Nat.choose] at hm; omega
  subst m
  refine ⟨v,⟨hv.sym,?_,?_⟩,he.symm⟩
  · intro a ha
    have ht : ∑ i, a i = d :=
      (degree_eq_sum a).symm.trans ((congrFun Finsupp.degree_eq_weight_one a).trans (hg ha))
    refine ⟨fun i => ⟨Nat.zero_le _,(monomial_le_degreeOf i
      (mem_support_iff.mpr ha)).trans (hcap i)⟩,ht,?_⟩
    intro s hs
    rw [show 1+s.card-1 = s.card by omega,Nat.sub_self,Nat.zero_add]
    exact residual_order hv hcap a ha (hd.trans ht.symm.le) s hs
  · have ht : globalRaise (dress 5 2 v) = 0 := by
      have hfx : dress 5 2 v = f := he.symm
      rw [hfx]
      exact hf.1.2
    rw [dress_raising, map_eq_zero_iff _ (dress_injective 5 2)] at ht
    simpa only [globalRaise,clusterRaise,vectorField,pow_zero,one_mul] using ht

theorem restore_delta {v : P 5} (hv : Leading 7 d v) :
    dress 5 2 v ∈ profile 5 2 (15+d) := by
  have hh : IsHomogeneous v d := by
    intro a ha
    apply (congrFun Finsupp.degree_eq_weight_one a).symm.trans
    rw [degree_eq_sum]
    exact (hv.support a ha).degree
  have hm : IsHomogeneous (dress 5 2 v) (15+d) := (Delta_grade 5 (2-1)).mul hh
  refine ⟨⟨hm,?_⟩,hv.local (by decide)⟩
  change globalRaise (dress 5 2 v) = 0
  rw [dress_raising,hv.raising,map_zero]

end FQHEResearch.JainA09Residual
