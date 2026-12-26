import FQHEResearch.JainActualQuotientExtrema
import FQHEResearch.JainResidualActualExtraction
import FQHEResearch.JainPairActualRemultiply
import FQHEResearch.JainRowMonomialAction

open scoped BigOperators
namespace FQHEResearch.JainActualResidualSupport
open FQHEResearch.JainActualQuotientExtrema
open FQHEResearch.JainActualProjectedExtrema
open FQHEResearch.JainActualSubsetDegree
open FQHEResearch.JainOrderedGrades
open FQHEResearch.JainParticleMaxGrade
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainResidualCoordinates
open FQHEResearch.JainResidualActualExtraction
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainPairActualRemultiply
open FQHEResearch.JainRowMonomialAction
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainSaturatedDegree
open FQHEResearch.JainRowSaturation

/-- Add precisely one ordered particle to a prefix: no coefficient
or dominance assumption. -/
theorem orderedDegree_succ {n : ℕ} (l : ℕ) (hl : l<2*n) (d : Exponent n) :
    orderedDegree (l+1) d=orderedDegree l d+d (particleAt ⟨l,hl⟩) := by
  classical
  let a : Fin n × Bool := particleAt ⟨l,hl⟩
  have ha := congrArg Fin.val (particleIndex_at (⟨l,hl⟩ : Fin (2*n)))
  change exponentLabel a=l at ha
  have he (c : Fin n × Bool) :
      (if exponentLabel c<l+1 then d c else 0)=
        (if exponentLabel c<l then d c else 0)+(if c=a then d c else 0) := by
    by_cases hc : c=a
    · subst c
      simp [ha]
    · have hn : exponentLabel c≠l := fun h =>
        hc (exponentLabel_injective n (h.trans ha.symm))
      rw [if_neg hc,add_zero]
      split_ifs <;> omega
  unfold orderedDegree
  simp_rw [he,Finset.sum_add_distrib]
  simp [a]

/-- Odd prefix = even prefix + the actual early particle of the
next pair; next even prefix adds its actual late particle. -/
theorem odd_prefix_add {n : ℕ} (i : Fin n) (d : Exponent n) :
    orderedDegree (2*i.val+1) d=prefixDegree i.val d+d (i,false) := by
  have hi := i.isLt
  rw [orderedDegree_succ (2*i.val) (by omega),orderedDegree_even]
  have he : particleAt (⟨2*i.val,by omega⟩ : Fin (2*n))=(i,false) := by
    apply (particleEquiv n).injective
    change particleIndex (particleAt _) =particleIndex (i,false)
    rw [particleIndex_at]
    apply Fin.ext
    rfl
  rw [he]

theorem even_prefix_pair_add {n : ℕ} (i : Fin n) (d : Exponent n) :
    prefixDegree (i.val+1) d=prefixDegree i.val d+d (i,false)+d (i,true) := by
  have hi := i.isLt
  rw [← orderedDegree_even]
  have he : 2*(i.val+1)=2*i.val+1+1 := by omega
  rw [he,orderedDegree_succ (2*i.val+1) (by omega),odd_prefix_add]
  have hh : particleAt (⟨2*i.val+1,by omega⟩ : Fin (2*n))=(i,true) := by
    apply (particleEquiv n).injective
    change particleIndex (particleAt _) =particleIndex (i,true)
    rw [particleIndex_at]
    apply Fin.ext
    rfl
  rw [hh]

theorem odd_minimum_formula (i : ℕ) :
    subsetMinimum 1 (2*i+1)=rootAdjusted 1 i+3*i := by
  rw [rootAdjusted_minimum 1 i (by omega)]
  unfold subsetMinimum
  rw [Finset.sum_range_succ,Finset.sum_range_succ]
  have he : shiftedRow (2*i)=i := by unfold shiftedRow; omega
  rw [he]
  simp <;> omega

/-- The actual common particle monomial contains every X_i. -/
theorem particleMonomial_X_dvd (n : ℕ) (c : Fin n × Bool) :
    (MvPolynomial.X c : Poly n)∣particleMonomial n := by
  classical
  unfold particleMonomial
  change (MvPolynomial.X c : Poly n) ∣ MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun _ : Fin n × Bool => (1 : ℕ))) (1 : ℝ)
  rw [← productTerm_monomial (fun _ : Fin n × Bool => (1 : ℕ)) (1 : ℝ)]
  unfold productTerm
  simp only [map_one,pow_one,one_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c)]
  exact dvd_mul_right _ _

theorem shifted_quotient_positive_coordinate {n : ℕ} (Q0 : Poly n) (d : Exponent n)
    (c : Fin n × Bool) (hd : MvPolynomial.coeff d (particleMonomial n*Q0)≠0) :
    1≤d c := by
  obtain ⟨H,hH⟩ := particleMonomial_X_dvd n c
  by_contra h
  apply hd
  rw [hH,mul_assoc]
  exact at_lower_bound_X_mul_zero (H*Q0) c 0 (fun _ _=>Nat.zero_le _) d (by omega)

/-- Actual residual early-power bound used in mixed coefficient
transport. Internal pair 3j comes from actual odd-prefix minimum;
left endpoint 1 comes from the actual common particle monomial;
right endpoint 3j+1 from exact even-pair total plus true maximal
single-particle residual exponent. No support hypothesis is
assumed for the desired residual leading polynomial. -/
theorem residual_early_from_extrema (k : ℕ) (Q0 : Poly (k+2))
    (hodd : ∀ j≤2*(k+2),degreeBound (orderedDegree j) false (subsetMinimum 1 j)
      (particleMonomial (k+2)*Q0))
    (hmax : ∀ c,degreeBound (coordinateDegree c) true (3*(k+2)-2)
      (particleMonomial (k+2)*Q0))
    (i : Fin (k+2)) :
    earlyPowerBound (residualLeading k (particleMonomial (k+2)*Q0))
      (i,false) (baseA k i) := by
  intro d hd
  have hm : atMinimum (fun j : Fin (k+3) => rootAdjusted 1 j.val) d := by
    by_contra hneg
    apply hd
    unfold residualLeading
    rw [coeff_leadingPrefix,if_neg hneg]
  have hnon : MvPolynomial.coeff d (particleMonomial (k+2)*Q0)≠0 := by
    intro hz
    apply hd
    unfold residualLeading
    rw [coeff_leadingPrefix,if_pos hm,hz]
  have hi := i.isLt
  cases ha : active k i
  · unfold baseA
    rw [if_neg (by simp [ha])]
    by_cases h0 : i.val=0
    · rw [h0]
      simpa using shifted_quotient_positive_coordinate Q0 d (i,false) hnon
    · have hlast : i.val=k+1 := by
        unfold active at ha
        have hnot : ¬ (0 < i.val ∧ i.val < k+1) := by simpa using ha
        omega
      have hprev := hm ⟨i.val,by omega⟩
      have hnext := hm ⟨i.val+1,by omega⟩
      change rootAdjusted 1 i.val=prefixDegree i.val d at hprev
      change rootAdjusted 1 (i.val+1)=prefixDegree (i.val+1) d at hnext
      rw [even_prefix_pair_add,← hprev] at hnext
      unfold rootAdjusted at hnext
      rw [Finset.sum_range_succ] at hnext
      rw [rootPairAdjusted_formula 1 i.val (by omega)] at hnext
      have hright := hmax (i,true) d hnon
      change d (i,true)≤3*(k+2)-2 at hright
      omega
  · unfold baseA
    rw [if_pos (by simp [ha])]
    have hmin := hodd (2*i.val+1) (by omega) d hnon
    change subsetMinimum 1 (2*i.val+1)≤orderedDegree (2*i.val+1) d at hmin
    rw [odd_minimum_formula,odd_prefix_add] at hmin
    have hprev := hm ⟨i.val,by omega⟩
    change rootAdjusted 1 i.val=prefixDegree i.val d at hprev
    omega

end FQHEResearch.JainActualResidualSupport
