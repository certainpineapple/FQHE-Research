import FQHEResearch.JainMixedPairOffsets
import FQHEResearch.JainTargetTransportActual
import FQHEResearch.JainCrossLeading

open scoped BigOperators
namespace FQHEResearch.JainResidualCoordinates
open FQHEResearch.JainMixedPairOffsets
open FQHEResearch.JainTargetTransportActual
open FQHEResearch.JainMixedWeightModel
open FQHEResearch.JainElectronicRequestedWord
open FQHEResearch.JainCrossVandermonde
open FQHEResearch.JainCrossLeading
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainSaturatedDegree
open FQHEResearch.JainProjectedCoefficient

/-- Shifted residual root pair exponents after stripping the cross
monomial and local pair Δ factor. Endpoint flags are R in this
residual convention (physical endpoints themselves are S-type). -/
def baseA (k : ℕ) (i : Fin (k+2)) : ℕ :=
  if active k i then 3*i.val else 3*i.val+1
def baseB (k : ℕ) (i : Fin (k+2)) : ℕ :=
  if active k i then 3*i.val+2 else 3*i.val+1

theorem baseB_pos (k : ℕ) (i : Fin (k+2)) : 1≤baseB k i := by
  unfold baseB
  split <;> omega

theorem base_pair_sum (k : ℕ) (i : Fin (k+2)) :
    baseA k i+baseB k i=rootPairAdjusted 1 i.val := by
  rw [rootPairAdjusted_formula 1 i.val (by omega)]
  unfold baseA baseB
  split_ifs <;> omega

/-- Exact physical exponent shift under cross later-variable
monomial, all q including q=1. Actual target word's physical
endpoint flags fixed true; residual endpoint flags fixed false. -/
theorem requested_residual_shift (k q : ℕ) (hq : 0<q)
    (s : Fin (k+2) → Bool) (hs : validWord (active k) s) :
    exponentVector (requestedExponent q (physicalWord s))=
      crossExponent (fun _ : CrossCopy (k+2) (q-1) => false)+
        wordExponent (baseA k) (baseB k) (fun _ => q-1) s := by
  ext c
  rcases c with ⟨i,b⟩
  rw [Finsupp.add_apply,lateExponent_value]
  change requestedExponent q (physicalWord s) (i,b)=
    2*(q-1)*i.val+(if b then baseB k i+(q-1)-(if s i then 1 else 0)
      else baseA k i+(if s i then 1 else 0))
  have hq1 : q=q-1+1 := by omega
  have hbase : q*(2*i.val)+i.val=2*(q-1)*i.val+3*i.val := by
    calc
      _ = (q-1+1)*(2*i.val)+i.val := by rw [← hq1]
      _ = _ := by ring
  cases ha : active k i
  · have hsi := hs i ha
    cases b <;> simp [requestedExponent,physicalWord,baseA,baseB,ha,hsi,hbase] <;> omega
  · cases b <;> cases hsi : s i <;>
      simp [requestedExponent,physicalWord,baseA,baseB,ha,hsi,hbase] <;> omega

/-- Actual residual word polynomial exponents have exactly the
residual leading even-prefix total plus one within-pair offset
for each earlier pair. -/
theorem residual_word_prefix (k q j : ℕ) (hj : j≤k+2)
    (s : Fin (k+2) → Bool) :
    prefixDegree j (wordExponent (baseA k) (baseB k) (fun _ => q-1) s)=
      rootAdjusted 1 j+(q-1)*j := by
  unfold prefixDegree
  rw [Fintype.sum_prod_type]
  have hp (i : Fin (k+2)) :
      (∑ b : Bool,if i.val<j then
        wordExponent (baseA k) (baseB k) (fun _ => q-1) s (i,b) else 0)=
        if i.val<j then rootPairAdjusted 1 i.val+(q-1) else 0 := by
    rw [Fintype.sum_bool]
    have hB := baseB_pos k i
    have he := base_pair_sum k i
    by_cases hi : i.val<j
    · simp only [if_pos hi]
      change (baseB k i+(q-1)-(if s i then 1 else 0))+
        (baseA k i+(if s i then 1 else 0))=rootPairAdjusted 1 i.val+(q-1)
      cases h : s i <;> simp [h] <;> omega
    · simp [hi]
  simp_rw [hp]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i<j then rootPairAdjusted 1 i+(q-1) else 0),← Finset.sum_filter]
  have he : (Finset.range (k+2)).filter (fun i => i<j)=Finset.range j := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he,Finset.sum_add_distrib]
  simp [rootAdjusted,mul_comm]

end FQHEResearch.JainResidualCoordinates
