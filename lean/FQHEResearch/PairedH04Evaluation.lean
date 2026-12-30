import FQHEResearch.PairedH04Offsets

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.PairedH01
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainActualPartial

open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA08OriginOrder

variable {k p : ℕ} (v : Four k p) (Q : P (N k))

/-- Evaluate the degree-six local part of Q on (0,0,1,1).
After the first two variables are set to zero, precisely the
seven splittings of degree six between the other two remain. -/
noncomputable def doublePair : ℂ :=
  ∑ a ∈ Finset.range 7, coeff (offset v a (6-a)) Q

theorem offset_flip (a b : ℕ) (h : rename (Equiv.swap (site k 2) (site k 3)) Q = Q) :
    coeff (offset v a b) Q = coeff (offset v b a) Q := by
  have e : Finsupp.mapDomain (Equiv.swap (site k 2) (site k 3)) (offset v a b) = offset v b a := by
    ext j
    obtain ⟨i,rfl⟩ := (Equiv.swap (site k 2) (site k 3)).surjective j
    rw [Finsupp.mapDomain_apply (Equiv.swap (site k 2) (site k 3)).injective]
    obtain ⟨_,_,h2,h3⟩ := rest_zero v
    by_cases ha : i = (site k 2)
    · subst i
      rw [Equiv.swap_apply_left]
      simp (config := {decide := true}) [offset,Finsupp.single_apply,h2,h3,site_eq]
    by_cases hb : i = (site k 3)
    · subst i
      rw [Equiv.swap_apply_right]
      simp (config := {decide := true}) [offset,Finsupp.single_apply,h2,h3,site_eq]
    rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    simp [offset,Finsupp.single_apply,Ne.symm ha,Ne.symm hb]
  have he := coeff_rename_exact (Equiv.swap (site k 2) (site k 3)) Q (offset v a b)
  rw [e,h] at he
  exact he.symm

theorem doublePair_eq (h : rename (Equiv.swap (site k 2) (site k 3)) Q = Q)
    (ho : orderAtLeast (firstThree k) 2 Q) :
    doublePair v Q = coeff (offset v 3 3) Q + 2 * coeff (offset v 2 4) Q := by
  have hz (a b : ℕ) (ha : a < 2) : coeff (offset v a b) Q = 0 := by
    by_contra hn
    have hh := ho _ hn
    rw [offset_degree] at hh
    omega
  norm_num [doublePair,Finset.sum_range_succ]
  rw [offset_flip v Q 6 0 h,offset_flip v Q 5 1 h,offset_flip v Q 4 2 h,
    hz 0 6 (by decide),hz 1 5 (by decide)]
  ring

theorem four_coefficients (hp : 0 < p) (ho : orderAtLeast (firstThree k) 2 Q) :
    fourTest v (innerFour k^(p-1)*Q) =
      coeff (offset v 3 3) Q + 2 * coeff (offset v 2 4) Q := by
  obtain ⟨h0,h1,_,_⟩ := rest_zero v
  have ha : (site k 2) ∈ firstThree k := by simp [firstThree]
  have hb : (site k 3) ∉ firstThree k := by simp [firstThree,(site_inj k).eq_iff]
  have h24 := edge_first (offset v 2 4) ho (offset_degree v 2 4) ha hb (p-1)
  have h23 := edge_next (offset v 2 3) ho (offset_degree v 2 3) ha hb (p-1)
  have hi : Finsupp.single (site k 2) 1 + offset v 2 3 = offset v 3 3 := by
    rw [offset,offset,← add_assoc,← Finsupp.single_add]
  have hj : Finsupp.single (site k 3) 1 + offset v 2 3 = offset v 2 4 := by
    unfold offset
    rw [show Finsupp.single (site k 3) 1 +
        (Finsupp.single (site k 2) 2 + (Finsupp.single (site k 3) 3 + v.rest)) =
        Finsupp.single (site k 2) 2 +
          ((Finsupp.single (site k 3) 1 + Finsupp.single (site k 3) 3) + v.rest) by ac_rfl,
      ← Finsupp.single_add]
  rw [hi,hj] at h23
  let F := innerFour k^(p-1)*Q
  change coeff (v.power true) F + ((p:ℂ)+1)*coeff (v.power false) F = _
  unfold F
  rw [four_power hp,four_power hp]
  simp only [if_true,Bool.false_eq_true,if_false]
  rw [peel,peel,h23,h24,Nat.cast_sub (show 1 ≤ p from hp),Nat.cast_one]
  · ring
  all_goals simp (config := {decide := true}) [offset,Finsupp.single_apply,site_eq,h0,h1]

/-- The four-electron test agrees with the double-pair evaluation
after exact division by the internal statistics factor. -/
theorem four_quotient (hp : 0 < p) (w : W k p) :
    let F := particleComplexEquiv (k+2) w.val
    ∃ R : P (N k), F = innerFour k^(p-1)*R ∧ ∀ u : Four k p, fourTest u F = doublePair u R := by
  obtain ⟨R,hR,hs⟩ := innerFour_quotient w hp
  refine ⟨R,hR,?_⟩
  intro u
  have h := stripped_three hp w R hR
  rw [hR,four_coefficients u R hp h,doublePair_eq u R hs h]

end FQHEResearch.PairedH04
