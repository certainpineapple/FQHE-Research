import FQHEResearch.JainA01SpectatorTestSections
import FQHEResearch.JainA01SixBoundary

open scoped BigOperators
namespace FQHEResearch.JainA01OriginalEq30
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
open Polynomial

noncomputable def physicalSectionSpan (k p : ℕ) (hp : 0<p) : Submodule ℂ (Polynomial ℂ) :=
  Submodule.span ℂ (Set.range (fun m : Block (k+3) false→ℕ =>
    (measuredSection k p hp (targetMeasure k p m)).val))

noncomputable def targetSpace (k p : ℕ) : Submodule ℂ (Polynomial ℂ) where
  carrier := {f | f∈sectionSpace (k+3) ((k+4)/2) ∧ f.eval (physicalParameter (p-1))=0}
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

theorem sections_subset_target (k p : ℕ) (hp : 0<p) :
    physicalSectionSpan k p hp≤targetSpace k p := by
  apply Submodule.span_le.mpr
  intro f hf
  obtain ⟨m,rfl⟩:=hf
  exact original_target_section k p hp m

theorem weighted_section_mem (r p : ℕ) (hp : 0<p) (v : Fin r→Bool) :
    (measuredSection (r+1) p hp (weightedTarget r p v)).val∈physicalSectionSpan (r+1) p hp := by
  have he : (measuredSection (r+1) p hp (weightedTarget r p v)).val=
      ∑ z : Fin r→Bool,C (outerWeight p v z:ℂ)*
        (measuredSection (r+1) p hp (targetMeasure (r+1) p (spectatorExp p z))).val := by
    apply section_unique_values
    intro q
    rw [measuredSection_eval]
    unfold weightedTarget
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,eval_finset_sum,
      eval_mul,eval_C,measuredSection_eval]
  rw [he]
  apply Submodule.sum_mem
  intro z _
  have hz : (measuredSection (r+1) p hp (targetMeasure (r+1) p (spectatorExp p z))).val∈
      physicalSectionSpan (r+1) p hp := Submodule.subset_span (Set.mem_range_self (spectatorExp p z))
  have hm:=Submodule.smul_mem (physicalSectionSpan (r+1) p hp) (outerWeight p v z:ℂ) hz
  rw [Algebra.smul_def] at hm
  exact hm

theorem target_parameter_nonzero (p : ℕ) :
    physicalParameter (p-1)≠0 ∧ 12*physicalParameter (p-1)-8≠0 := by
  rw [← physicalParameter_eq]
  let x:=parameter (((p-1)+1:ℕ):ℝ)
  have hx : 3<x := by
    unfold x parameter
    have h : 0<(((p-1)+1:ℕ):ℝ) := by positivity
    linarith [one_div_pos.mpr h]
  constructor
  · exact_mod_cast (ne_of_gt (show 0<x by linarith))
  · exact_mod_cast (ne_of_gt (show 0<12*x-8 by linarith))

theorem kernel_basis_member (r p j : ℕ) (hp : 0<p) (hj : 1+2*j≤r) :
    X^2*(X-C (physicalParameter (p-1)))*T^j∈physicalSectionSpan (r+1) p hp := by
  let t:=physicalParameter (p-1)
  obtain ⟨_,hn⟩:=target_parameter_nonzero p
  have hs:=weighted_section_mem r p hp (outerProbe r j hj)
  rw [kernel_section_eq r p j hp hj] at hs
  have hscale : C (-(12*t-8)⁻¹)*C (12*t-8)=C (-1:ℂ) := by
    rw [← map_mul]
    congr 1
    have hne : 12*t-8≠0:=hn
    field_simp [hne]
  have he : (-(12*t-8)⁻¹) • kernelTest r p j hj =
      X^2*(X-C t)*T^j := by
    rw [Algebra.smul_def]
    unfold kernelTest
    change C (-(12*t-8)⁻¹)*(C (12*t-8)*(C t-X)*X^2*T^j)=_
    calc
      _= (C (-(12*t-8)⁻¹)*C (12*t-8))*(C t-X)*X^2*T^j := by ring
      _= _ := by rw [hscale]; simp only [map_neg,map_one,neg_mul,one_mul]; ring
  rw [← he]
  exact Submodule.smul_mem _ _ hs

theorem target_subset_sections_succ (r p : ℕ) (hp : 0<p) :
    targetSpace (r+1) p≤physicalSectionSpan (r+1) p hp := by
  let d:=((r+1)+4)/2
  let t:=physicalParameter (p-1)
  have ht : t≠0:=(target_parameter_nonzero p).1
  let g:=cuspTest r p
  have hgmem : g∈physicalSectionSpan (r+1) p hp := by
    have hs:=weighted_section_mem r p hp (fun _=>true)
    rw [cusp_section_eq r p hp] at hs
    exact hs
  have hg : target (r+4) d t g := sections_subset_target (r+1) p hp hgmem
  have hg0 : g.eval 0≠0 := by
    unfold g
    rw [cuspTest_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ ht)
  intro f hf
  have hf' : target (r+4) d t f:=hf
  by_cases h : 3≤d
  · obtain ⟨a,ha,_⟩:=target_unique_decomposition (r+4) d h t ht g hg hg0 f hf'
    rw [ha]
    apply Submodule.add_mem
    · have hm:=Submodule.smul_mem (physicalSectionSpan (r+1) p hp) a.1 hgmem
      rw [Algebra.smul_def] at hm
      exact hm
    · unfold shiftedPolynomial
      rw [Finset.mul_sum]
      apply Submodule.sum_mem
      intro j _
      have hj : 1+2*j.val≤r := by have h:=j.isLt; dsimp [d] at *; omega
      have hm:=kernel_basis_member r p j.val hp hj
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
    have hm:=Submodule.smul_mem (physicalSectionSpan (r+1) p hp) c hgmem
    rw [Algebra.smul_def] at hm
    exact hm

theorem target_subset_sections_zero (p : ℕ) (hp : 0<p) :
    targetSpace 0 p≤physicalSectionSpan 0 p hp := by
  let t:=physicalParameter (p-1)
  have ht : t≠0:=(target_parameter_nonzero p).1
  let g:=sixCuspTest p
  have hgmem : g∈physicalSectionSpan 0 p hp := by
    unfold g
    rw [← six_cusp_section_eq p hp]
    exact Submodule.subset_span (Set.mem_range_self noSpectator)
  have hg : target 3 2 t g:=sections_subset_target 0 p hp hgmem
  have hg0 : g.eval 0≠0 := by
    unfold g
    rw [sixCuspTest_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  intro f hf
  obtain ⟨c,hc⟩ := target_degree_two 3 t ht g hg hg0 f hf
  rw [hc]
  have hm:=Submodule.smul_mem (physicalSectionSpan 0 p hp) c hgmem
  rw [Algebra.smul_def] at hm
  exact hm

/-- Literal original Eq30: actual physical six-coefficient
spectator measurements span all cusp sections vanishing at
the target. n=k+3, arbitrary p>0, no rank/zero-mode assumption. -/
theorem original_Eq30 (k p : ℕ) (hp : 0<p) :
    physicalSectionSpan k p hp=targetSpace k p := by
  apply le_antisymm (sections_subset_target k p hp)
  cases k with
  | zero=>exact target_subset_sections_zero p hp
  | succ r=>exact target_subset_sections_succ r p hp

end FQHEResearch.JainA01OriginalEq30
