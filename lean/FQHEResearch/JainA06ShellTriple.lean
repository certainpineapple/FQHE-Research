import FQHEResearch.JainA06ShellLarge

/-! §14. For p = 1,2 no pair channel is excluded. For larger p
transfer the fixed triple functional from a sufficiently large shell. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel

variable {p k M d : ℕ} {I : Type} {L : I → ShellTerm p}

theorem K_levels (p : ℕ) (f : FluxSpace k M) :
    f.val ∈ K k p ↔ Statistics p f.val ∧ Prefix p 5 (physicalEquiv k M f) := by
  rw [K_physical p (fun _ => 1) (fun _ _ _ => one_pos),
    levels_H0 p _ (fun _ _ _ => one_pos)]

theorem triple_allowed (hk : k = 2) (hp : p ≤ 2) (hd : cutoff p 3 ≤ d)
    {f : FluxSpace k M} (hs : Statistics p f.val)
    (hf : physicalEquiv k M f ∈ peakSpace Finset.univ d) : f.val ∈ K k p := by
  subst k
  rw [K_levels]
  refine ⟨hs,?_⟩
  intro j hl _ _ S hS
  have ht := Finset.card_le_univ S
  rw [Fintype.card_fin] at ht
  rcases (show j = 1 ∨ j = 2 by omega) with rfl|rfl
  · apply (pair_level hs).mp _ S hS
    intro i
    have hi := i.isLt
    omega
  · rw [Finset.eq_univ_of_card S (by simp [hS])]
    rw [peak_flux_iff] at hf
    exact Submodule.subset_span ⟨f,d,0,hd,hf.1,hf.2,rfl⟩

theorem low_KTest (hk : k = 2) (q : Direction k M) (hd : q.m < cutoff p 3) :
    KTest p q := by
  subst k
  intro f hf _
  have h := ((K_levels p f).mp hf).2 2 (by decide) (by decide) (by decide)
    Finset.univ (by simp)
  have hp : q.v ∈ lowRelativeSpan Finset.univ (cutoff p 3) :=
    excluded_le_low (fun _ : Unit => q) (fun _ => hd)
      (Submodule.subset_span ⟨(),0,rfl⟩)
  exact (Submodule.mem_orthogonal _ _).mp (high_le_low_orthogonal _ _ h) _ hp

theorem triple_test (hp : 1 ≤ p) (h : UniqueShells L) (i : I)
    (hk : (L i).k = 2) (s : ℕ) : KTest p ((L i).q s) := by
  obtain ⟨B,hB⟩ := (L i).present
  let n := B + largeEnough p (L i).k (L i).m + cap p s
  have hbig : largeEnough p (L i).k (L i).m ≤ n+3 := by unfold n; omega
  have htest := large_term_test hp h i (by omega) hbig
  have hn := hB (n+1) (by unfold n; omega)
  have he := (L i).degree (n+1)
  have he' := (L i).degree s
  by_cases hlow : ((L i).q s).m < cutoff p 3
  · exact low_KTest hk _ hlow
  by_cases hsmall : p ≤ 2
  · let q := (L i).q (n+1)
    let g := (physicalEquiv _ _).symm q.v
    have hg : physicalEquiv _ _ g = q.v := (physicalEquiv _ _).apply_symm_apply _
    have hpeak : physicalEquiv _ _ g ∈ peakSpace Finset.univ q.m := by rw [hg]; exact q.peak
    have hK := triple_allowed hk hsmall (by unfold q; omega)
      ((L i).tripleStats hk hsmall (n+1)) hpeak
    have hz := htest g hK hpeak
    rw [hg] at hz
    exact False.elim (hn (inner_self_eq_zero.mp hz))
  intro f hf hpeak
  by_cases hz : ((L i).q s).v = 0
  · rw [hz,inner_zero_left]
  have hle : cap p s ≤ cap p (n+1) := by
    change cap p s ≤ flux n p
    unfold flux n
    omega
  let g : FluxSpace (L i).k (cap p (n+1)) := ⟨f.val,fun j => (f.prop j).trans hle⟩
  have hb : Before p f.val := ⟨hf.1,fun S a _ b o ho =>
    hf.2 S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,b⟩) o ho⟩
  rw [he'] at hpeak
  have hgp : physicalEquiv _ _ g ∈ peakSpace Finset.univ (L i).m := by
    rw [peak_flux_iff,weight_grade] at hpeak ⊢
    have hr : clusterRaise Finset.univ f.val = 0 := congrArg Subtype.val hpeak.1
    exact ⟨Subtype.ext hr,hpeak.2⟩
  obtain ⟨A,hA⟩ := (L i).tripleFixed hk (by omega)
  rw [← reading_inner,hA s hz f hb hpeak]
  change A g.val = 0
  rw [← hA (n+1) hn g hb hgp,reading_inner]
  exact htest g hf (by rw [he]; exact hgp)

end FQHEResearch.JainA06
