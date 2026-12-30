import FQHEResearch.JainA09First
import FQHEResearch.JainA09Eight
import FQHEResearch.JainA05CoefficientDegree
import FQHEResearch.JainA05LocalRestriction

/-! Paper I, §27. The coefficient at the maximal possible single
power is in the unique minimal five-particle row line. Thus a₀₀
detects the entire excess over the six-particle closed-shell cap. -/

open MvPolynomial
namespace FQHEResearch.JainA09Top
open FQHEResearch
open JainA05RankStability.Exterior JainA05Detector JainA02RelativeIdeal
open JainA01LocalRieszDirection JainA01OriginalLocalBinding JainA02FluxBasis
open JainA05CoefficientDegree JainA05LocalRestriction JainA08Orbit
open JainA09Profile JainA09Grade JainA09First JainA09Rows JainA09Eight

variable {p : ℕ} {f : P 5}

def lastSplit : Split 5 0 4 :=
  (finSumFinEquiv (m:=5) (n:=1)).symm.trans (Equiv.sumComm _ _)

noncomputable def topExp (p : ℕ) : Exp 0 := Finsupp.equivFunOnFinite.symm (fun _ => 5*p+2)

theorem top_restrict {d : Exp 5} (hd : d 5 = 5*p+2) :
    restrictExp (outIdx lastSplit) d = topExp p := by
  ext i
  fin_cases i
  exact hd

theorem top_line (hp : 1 ≤ p) (hf : f ∈ profile 5 p (sixCut p)) :
    ∃ a : ℂ, a • JainA09MonomialRows.det p rows5 = coefficient lastSplit (topExp p) f := by
  apply five_kernel hp (coefficient_K _ _ hf.2)
  have hd : (topExp p).degree = 5*p+2 := by rw [degree_eq_sum,Fin.sum_univ_one]; rfl
  have hh : IsHomogeneous f (sixCut p) := hf.1.1
  have h := coefficient_homogeneous lastSplit (topExp p) hh
  rw [hd,show sixCut p - (5*p+2) = 10*p+1 by unfold sixCut; omega] at h
  exact h

theorem top_zero (hp : 1 ≤ p) (hf : f ∈ profile 5 p (sixCut p))
    (hz : coeff (label16 p false false) f = 0) :
    coefficient lastSplit (topExp p) f = 0 := by
  obtain ⟨v,hv,hne⟩ := eight_witness hp
  obtain ⟨a,ha⟩ := top_line hp hf
  obtain ⟨b,hb⟩ := top_line hp (six_profile hp (show v ∈ L6 p by rw [six_rows hp]; exact hv))
  have h : (label16 p false false) 5 = 5*p+2 := rfl
  rw [coeff_separate lastSplit,top_restrict h,← hb,coeff_smul,smul_eq_mul] at hne
  rw [coeff_separate lastSplit,top_restrict h,← ha,coeff_smul,smul_eq_mul] at hz
  rw [← ha,(mul_eq_zero.mp hz).resolve_right (right_ne_zero_of_mul hne),zero_smul]

theorem top_cap (hp : 1 ≤ p) (hf : f ∈ profile 5 p (sixCut p))
    (hz : coeff (label16 p false false) f = 0) :
    f ∈ FluxSpace 5 (5*p+1) := by
  have ht : degreeOf 5 f ≤ 5*p+1 := by
    apply degreeOf_le_iff.mpr
    intro d hd
    by_contra hn
    have hu := (monomial_le_degreeOf 5 hd).trans (profile_cap hf 5)
    have he : d 5 = 5*p+2 := by omega
    apply mem_support_iff.mp hd
    rw [coeff_separate lastSplit,top_restrict he,top_zero hp hf hz,coeff_zero]
  intro i
  apply degreeOf_le_iff.mpr
  intro d hd
  let σ := Equiv.swap i (5 : Fin 6)
  have he := coeff_rename_exact σ f d
  rw [(statistics_iff p f).mp hf.2.1 σ,coeff_smul] at he
  have hn : coeff (Finsupp.mapDomain σ d) f ≠ 0 := by
    intro h
    rw [h,smul_zero] at he
    exact (mem_support_iff.mp hd) he.symm
  have h := (monomial_le_degreeOf (σ i) (mem_support_iff.mpr hn))
  rw [Finsupp.mapDomain_apply σ.injective,show σ i = 5 from Equiv.swap_apply_left _ _] at h
  exact h.trans ht

end FQHEResearch.JainA09Top
