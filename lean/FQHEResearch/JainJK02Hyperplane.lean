import FQHEResearch.JainJK02NormalAt
import FQHEResearch.JainA01OriginalEq30

open scoped BigOperators
namespace FQHEResearch.JainJK02Hyperplane
open FQHEResearch.JainA01SpectatorSplit
open FQHEResearch.JainA01PhysicalSpectatorRows
open FQHEResearch.JainA01SpectatorTestSections
open FQHEResearch.JainA01SixBoundary
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainCuspNormal
open FQHEResearch.JainCuspSections
open FQHEResearch.JainCuspHyperplaneSpan
open FQHEResearch.JainCuspShiftedPowers
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainLocalTransfer
open JainJK02NormalAt JainJK02Curve
open Polynomial

noncomputable def sectionSpanAt (k p : ℕ) (hp : 0<p) (t : ℂ) : Submodule ℂ (Polynomial ℂ) :=
  Submodule.span ℂ (Set.range (fun m : Block (k+3) false→ℕ =>
    (measuredSection k p hp (rowAt k p t m)).val))

noncomputable def targetSpaceAt (k _p : ℕ) (t : ℂ) : Submodule ℂ (Polynomial ℂ) where
  carrier := {f | f∈sectionSpace (k+3) ((k+4)/2) ∧ f.eval t=0}
  zero_mem' := ⟨Submodule.zero_mem _,by simp⟩
  add_mem' := by
    intro f g hf hg
    exact ⟨Submodule.add_mem _ hf.1 hg.1,by rw [eval_add,hf.2,hg.2,add_zero]⟩
  smul_mem' := by
    intro c f hf
    refine ⟨Submodule.smul_mem _ c hf.1,?_⟩
    rw [Algebra.smul_def]
    change (C c*f).eval _=0
    rw [eval_mul,eval_C,hf.2,mul_zero]

theorem sections_subset_targetAt (k p : ℕ) (hp : 0<p) (t : ℂ) :
    sectionSpanAt k p hp t≤targetSpaceAt k p t := by
  apply Submodule.span_le.mpr
  intro f hf
  obtain ⟨m,rfl⟩:=hf
  exact ⟨(measuredSection k p hp (rowAt k p t m)).prop, by
    change (original_Eq4_equiv k p hp (rowAt k p t m)).val.eval t=0
    rw [← curveState_value]
    exact rowAt_curve_zero k p hp t m⟩

theorem weighted_section_memAt (r p : ℕ) (hp : 0<p) (t : ℂ) (v : Fin r→Bool) :
    (measuredSection (r+1) p hp (weightedRowAt r p t v)).val∈sectionSpanAt (r+1) p hp t := by
  have he : (measuredSection (r+1) p hp (weightedRowAt r p t v)).val=
      ∑ z : Fin r→Bool,C (outerWeight p v z:ℂ)*
        (measuredSection (r+1) p hp (rowAt (r+1) p t (spectatorExp p z))).val := by
    apply section_unique_values
    intro q
    rw [measuredSection_eval]
    unfold weightedRowAt
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,eval_finset_sum,
      eval_mul,eval_C,measuredSection_eval]
  rw [he]
  apply Submodule.sum_mem
  intro z _
  have hz : (measuredSection (r+1) p hp (rowAt (r+1) p t (spectatorExp p z))).val∈
      sectionSpanAt (r+1) p hp t := Submodule.subset_span (Set.mem_range_self (spectatorExp p z))
  have hm:=Submodule.smul_mem (sectionSpanAt (r+1) p hp t) (outerWeight p v z:ℂ) hz
  rw [Algebra.smul_def] at hm
  exact hm

theorem kernel_basis_memberAt (r p j : ℕ) (hp : 0<p) (hj : 1+2*j≤r) (t : ℂ) (hn : 12*t-8≠0) :
    X^2*(X-C t)*T^j∈sectionSpanAt (r+1) p hp t := by
  have hs:=weighted_section_memAt r p hp t (outerProbe r j hj)
  rw [weightedRowAt_kernel_section r p j hp hj t] at hs
  have hscale : C (-(12*t-8)⁻¹)*C (12*t-8)=C (-1:ℂ) := by
    rw [← map_mul]
    congr 1
    have hne : 12*t-8≠0:=hn
    field_simp [hne]
  have he : (-(12*t-8)⁻¹) • (C (12*t-8)*(C t-X)*X^2*T^j) =
      X^2*(X-C t)*T^j := by
    rw [Algebra.smul_def]
    change C (-(12*t-8)⁻¹)*(C (12*t-8)*(C t-X)*X^2*T^j)=_
    calc
      _= (C (-(12*t-8)⁻¹)*C (12*t-8))*(C t-X)*X^2*T^j := by ring
      _= _ := by rw [hscale]; simp only [map_neg,map_one,neg_mul,one_mul]; ring
  rw [← he]
  exact Submodule.smul_mem _ _ hs

theorem target_subset_sections_succAt (r p : ℕ) (hp : 0<p) (t : ℂ) (ht : t≠0) (hn : 12*t-8≠0) :
    targetSpaceAt (r+1) p t≤sectionSpanAt (r+1) p hp t := by
  let d:=((r+1)+4)/2
  let g:=cuspAt r t
  have hgmem : g∈sectionSpanAt (r+1) p hp t := by
    have hs:=weighted_section_memAt r p hp t (fun _=>true)
    rw [weightedRowAt_cusp_section r p hp t] at hs
    exact hs
  have hg : target (r+4) d t g := sections_subset_targetAt (r+1) p hp t hgmem
  have hg0 : g.eval 0≠0 := by
    unfold g
    rw [cuspAt_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ ht)
  intro f hf
  have hf' : target (r+4) d t f:=hf
  by_cases h : 3≤d
  · obtain ⟨a,ha,_⟩:=target_unique_decomposition (r+4) d h t ht g hg hg0 f hf'
    rw [ha]
    apply Submodule.add_mem
    · have hm:=Submodule.smul_mem (sectionSpanAt (r+1) p hp t) a.1 hgmem
      rw [Algebra.smul_def] at hm
      exact hm
    · unfold shiftedPolynomial
      rw [Finset.mul_sum]
      apply Submodule.sum_mem
      intro j _
      have hj : 1+2*j.val≤r := by have h:=j.isLt; dsimp [d] at *; omega
      have hm:=kernel_basis_memberAt r p j.val hp hj t hn
      have he : X^2*(X-C t)*(C (a.2 j)*T^j.val)=
        a.2 j • (X^2*(X-C t)*T^j.val) := by
        rw [Algebra.smul_def]
        change _=C (a.2 j)*_
        ring
      rw [he]
      exact Submodule.smul_mem _ _ hm
  · have hd : d=2:=by dsimp [d] at *; omega
    rw [hd] at hg hf'
    obtain ⟨c,hc⟩:=target_degree_two (r+4) t ht g hg hg0 f hf'
    rw [hc]
    have hm:=Submodule.smul_mem (sectionSpanAt (r+1) p hp t) c hgmem
    rw [Algebra.smul_def] at hm
    exact hm

theorem target_subset_sections_zeroAt (p : ℕ) (hp : 0<p) (t : ℂ) (ht : t≠0) :
    targetSpaceAt 0 p t≤sectionSpanAt 0 p hp t := by
  let g:=sixCuspAt t
  have hgmem : g∈sectionSpanAt 0 p hp t := by
    unfold g
    rw [← sixRowAt_section p hp t]
    exact Submodule.subset_span (Set.mem_range_self noSpectator)
  have hg : target 3 2 t g:=sections_subset_targetAt 0 p hp t hgmem
  have hg0 : g.eval 0≠0 := by
    unfold g
    rw [sixCuspAt_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  intro f hf
  obtain ⟨c,hc⟩ := target_degree_two 3 t ht g hg hg0 f hf
  rw [hc]
  have hm:=Submodule.smul_mem (sectionSpanAt 0 p hp t) c hgmem
  rw [Algebra.smul_def] at hm
  exact hm

/-- JK02: all varying physical test rows span the evaluation kernel at t,
with independent fixed p. Both nonvanishing premises hold on [3,4]. -/
theorem sectionSpanAt_eq (k p : ℕ) (hp : 0<p) (t : ℂ) (ht : t≠0) (hn : 12*t-8≠0) :
    sectionSpanAt k p hp t=targetSpaceAt k p t := by
  apply le_antisymm (sections_subset_targetAt k p hp t)
  cases k with
  | zero=>exact target_subset_sections_zeroAt p hp t ht
  | succ r=>exact target_subset_sections_succAt r p hp t ht hn

end FQHEResearch.JainJK02Hyperplane
