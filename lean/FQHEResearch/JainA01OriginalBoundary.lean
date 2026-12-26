import FQHEResearch.JainA01OriginalHamiltonian

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA01OriginalBoundary
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01HighestProjection
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02AngularProjector
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02FourBoundary
open FQHEResearch.JainA02FourCompletion
open FQHEResearch.JainFourCommonFlux

/-- Exactly no six-particle subset exists at four particles. -/
theorem originalH_four_eq_H0 (p M : ℕ) (g : ℕ→ℝ) (g6 : ℝ) :
    originalH (N:=3) (M:=M) p g g6=H0 p g := by
  unfold originalH
  have h : ∑ S:Finset (Fin 4),(g6:ℂ)•QAt (M:=M) p S=0 := by
    apply Finset.sum_eq_zero
    intro S _
    have hc : S.card≤4 := by
      have he:=Finset.card_le_univ S
      simpa using he
    have hne : S.card≠6:=by omega
    simp [QAt,hne]
  rw [h,add_zero]

/-- The original four-particle boundary is the sole projected
native Jain state without needing a six-body term. -/
theorem original_Eq31_four (p : ℕ) (hp : 0<p) (g : ℕ→ℝ) (g6 : ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (f : FluxSpace 3 (p*3))
    (hpar : ∀ σ:Equiv.Perm (Fin 4),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P 3)^(p-1))*f.val) :
    originalH p g g6 (physicalEquiv _ _ f)=0 ↔∃ a:ℂ,f.val=a•nativeFour p := by
  rw [originalH_four_eq_H0 p (p*3) g g6]
  constructor
  · intro hz
    obtain ⟨a,ha⟩:=(four_physical_unique p hp g hg f).mp ⟨hpar,hz⟩
    exact ⟨a,ha.symm⟩
  · rintro ⟨a,ha⟩
    exact ((four_physical_unique p hp g hg f).mpr ⟨a,ha.symm⟩).2

theorem originalH_four_lower_flux (p m : ℕ) (hp : 0<p) (hm : m<p*3)
    (g : ℕ→ℝ) (g6 : ℝ) (hg : ∀ j,2≤j→j≤5→0<g j)
    (f : FluxSpace 3 m)
    (hpar : ∀ σ:Equiv.Perm (Fin 4),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P 3)^(p-1))*f.val)
    (hz : originalH p g g6 (physicalEquiv _ _ f)=0) : f=0 := by
  rw [originalH_four_eq_H0 p m g g6] at hz
  exact four_lower_flux_no_zero p m hp hm g hg f hpar hz

/-- If the physical local Riesz direction is nonzero, its actual
highest twice-spin is a nonnegative integer (6M−2s), giving the
single permitted spin 3M−s. -/
theorem localDirection_weight (p M : ℕ) (hn : localDirection p M≠0) :
    ∃ r:ℕ,weightAt M (Finset.univ : Finset (Fin 6)) (sixCut p)=(r:ℂ) := by
  obtain ⟨f,hf⟩:=(physicalEquiv 5 M).surjective (localDirection p M)
  have hm := (localDirection_mem p M).1
  rw [← hf] at hm
  obtain ⟨hR,hZ⟩:=(peak_mem Finset.univ (sixCut p) _).mp hm
  have hfne : f≠0 := by
    intro hz
    exact hn (by rw [← hf,hz,map_zero])
  have hRf : raiseFlux Finset.univ f=0 := by
    apply (physicalEquiv 5 M).injective
    simpa only [transport_apply,map_zero] using hR
  have hZf : zFlux Finset.univ f=weightAt M (Finset.univ : Finset (Fin 6)) (sixCut p)•f := by
    apply (physicalEquiv 5 M).injective
    simpa only [transport_apply,map_smul] using hZ
  exact weight_natural Finset.univ f (sixCut p) hfne hRf hZf

theorem localDirection_absent (p M : ℕ) (h : 6*M<2*sixCut p) :
    localDirection p M=0 := by
  by_contra hn
  obtain ⟨r,hr⟩:=localDirection_weight p M hn
  have hC:=congrArg Complex.re hr
  unfold weightAt at hC
  simp only [Finset.card_univ,Fintype.card_fin] at hC
  push_cast at hC
  simp at hC
  have h' : (6*(M:ℝ))<2*(sixCut p:ℝ):=by exact_mod_cast h
  have hr0 : 0≤(r:ℝ):=by positivity
  linarith

theorem directionalQ_zero_direction {N : ℕ} {J : Type*} [Fintype J]
    (e : Fin (N+1)≃Fin 6⊕J) (p M : ℕ) (h : localDirection p M=0) :
    directionalQ e p M=0 := by
  apply LinearMap.ext
  intro x
  change directionalQ e p M x=0
  apply (directionalQ_zero_iff e p M x).mpr
  intro v r
  rw [h]
  have hz : descent (transport (lowerFlux (N:=5) (M:=M) Finset.univ)) r 0=0 := by
    induction r with
    | zero=>rfl
    | succ r ih=>rw [descent,ih,map_zero]
  rw [hz,inner_zero_left]

end FQHEResearch.JainA01OriginalBoundary
