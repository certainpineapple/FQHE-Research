import FQHEResearch.JainOrderedGrades
import FQHEResearch.JainVandermondeFactorization

open scoped BigOperators
namespace FQHEResearch.JainParticleMaxGrade
open FQHEResearch.JainAdditiveGrade
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainVandermondeMinimum
open FQHEResearch.JainVandermondeFactorization
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainOrderedGrades

def coordinateDegree {n : ℕ} (c : Fin n × Bool) (d : Exponent n) : ℕ := d c

theorem coordinateDegree_add {n : ℕ} (c : Fin n × Bool) (d e : Exponent n) :
    coordinateDegree c (d+e)=coordinateDegree c d+coordinateDegree c e := rfl

theorem coordinateDegree_single {n : ℕ} (c i : Fin n × Bool) :
    coordinateDegree c (Finsupp.single i 1)=if i=c then 1 else 0 := by
  classical
  unfold coordinateDegree
  simp [Finsupp.single_apply]

/-- Actual two-term difference has coordinate maximum 1 when
incident to this particle and zero otherwise. -/
theorem difference_coordinate_max {n : ℕ} (c a b : Fin n × Bool) (hab : a≠b) :
    exactBound (coordinateDegree c) true (if a=c∨b=c then 1 else 0) (difference a b) := by
  classical
  constructor
  · intro d hd
    rw [difference_coeff] at hd
    change coordinateDegree c d ≤ (if a=c∨b=c then 1 else 0)
    by_cases ha : d=Finsupp.single a 1
    · rw [ha,coordinateDegree_single]
      by_cases hac : a=c <;> simp [hac]
    · by_cases hb : d=Finsupp.single b 1
      · rw [hb,coordinateDegree_single]
        by_cases hbc : b=c <;> simp [hbc]
      · simp [ha,hb] at hd
  · by_cases ha : a=c
    · refine ⟨Finsupp.single a 1,?_,?_⟩
      · rw [difference_coeff]
        simp [single_ne_of_ne a b hab]
      · simp [coordinateDegree_single,ha]
    · refine ⟨Finsupp.single b 1,?_,?_⟩
      · rw [difference_coeff]
        simp [single_ne_of_ne b a (Ne.symm hab)]
      · simp [coordinateDegree_single,ha]

/-- Exactly one incident unordered pair per other physical
particle; actual ascending edge orientation determined by labels. -/
def incidentEquiv {n : ℕ} (c : Fin n × Bool) :
    {e : FullEdge n // e.val.1=c∨e.val.2=c} ≃ {i : Fin n × Bool // i≠c} where
  toFun e := if h : e.val.val.1=c then
    ⟨e.val.val.2,by intro he; have hp:=e.val.prop; rw [h,he] at hp; omega⟩
    else ⟨e.val.val.1,h⟩
  invFun i :=
    if h : exponentLabel c<exponentLabel i.val then
      ⟨⟨(c,i.val),h⟩,Or.inl rfl⟩
    else
      ⟨⟨(i.val,c),by
        have he : exponentLabel i.val≠exponentLabel c :=
          fun h' => i.prop (FQHEResearch.JainElectronicSaturation.exponentLabel_injective n h')
        change exponentLabel i.val < exponentLabel c
        omega⟩,Or.inr rfl⟩
  left_inv e := by
    by_cases h : e.val.val.1=c
    · have he : exponentLabel c<exponentLabel e.val.val.2 := by
        have ht:=e.val.prop
        change exponentLabel e.val.val.1 < exponentLabel e.val.val.2 at ht
        rwa [h] at ht
      simp only [dif_pos h,dif_pos he]
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext h.symm rfl
    · have he : e.val.val.2=c := e.prop.resolve_left h
      have hh : ¬ exponentLabel c<exponentLabel e.val.val.1 := by
        have ht := e.val.prop
        rw [he] at ht
        omega
      simp only [dif_neg h,dif_neg hh]
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext rfl he.symm
  right_inv i := by
    by_cases h : exponentLabel c<exponentLabel i.val
    · simp [h]
    · simp [h,i.prop]

theorem incident_count {n : ℕ} (c : Fin n × Bool) :
    (∑ e : FullEdge n,if e.val.1=c∨e.val.2=c then 1 else 0)=2*n-1 := by
  classical
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun e : FullEdge n => e.val.1=c∨e.val.2=c)
    (Finset.univ.filter _) (by intro e; simp) (fun _ => (1 : ℕ))]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [Fintype.card_congr (incidentEquiv c)]
  let E : {i : Fin n × Bool // i≠c} ≃ ↥(Finset.univ.erase c) :=
    ⟨fun i => ⟨i.val,by simp [i.prop]⟩,
     fun i => ⟨i.val,Finset.ne_of_mem_erase i.prop⟩,
     fun i => Subtype.ext rfl,fun i => Subtype.ext rfl⟩
  rw [Fintype.card_congr E,Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ c)]
  simp [Nat.mul_comm]

/-- Actual Δ^k has exact maximum k(2n-1) in each particle
coordinate, not merely a generic total-degree estimate. -/
theorem orderedVander_coordinate_max (n k : ℕ) (c : Fin n × Bool) :
    exactBound (coordinateDegree c) true (k*(2*n-1)) ((orderedVandermonde n)^k) := by
  apply exactBound_pow_grade _ (coordinateDegree_add c) rfl
  have hfull : orderedVandermonde n=∏ e : FullEdge n,fullEdgeFactor e := by
    rw [← (orderedEdgeEquiv n).prod_comp,Fintype.prod_sigma]
    rfl
  rw [hfull,← incident_count c]
  apply exactBound_prod_grade _ (coordinateDegree_add c) rfl
  intro e _
  have hne : e.val.1≠e.val.2 := by intro he; have h:=e.prop; rw [he] at h; omega
  exact difference_coordinate_max c e.val.1 e.val.2 hne

end FQHEResearch.JainParticleMaxGrade
