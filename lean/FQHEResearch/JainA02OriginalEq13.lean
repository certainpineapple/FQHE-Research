import FQHEResearch.JainA02TargetFlux
import FQHEResearch.JainA02PhysicalH0

open scoped BigOperators
namespace FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02TargetFlux
open FQHEResearch.JainA02TargetStatistics
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainActualPartial

def N (k : ℕ) : ℕ := 2*(k+2)+1
def flux (k p : ℕ) : ℕ := p*(2*(k+3)-1)+(k+3)-2

theorem count_eq (k : ℕ) : N k+1=2*(k+3) := by unfold N; omega

noncomputable def Z (k p : ℕ) : Submodule ℂ (P (N k)) :=
  algebraicZeroSpace (N k) (k+3) p (count_eq k)

noncomputable def Zpair (k p : ℕ) : Submodule ℂ (JainActualPartial.CPoly (k+3)) :=
  (Z k p).comap (particleComplexEquiv (k+2)).toLinearMap

theorem hatState_zero (k p q : ℕ) (hp : 0<p) :
    particleComplexEquiv (k+2) (hatState k p q)∈Z k p := by
  change AlgebraicZero (k+3) p _
  refine ⟨count_eq k,hatState_parity k p q,hatState_flux k p q hp,?_,?_,?_,?_⟩
  all_goals
    intro S o hS ho
    have h:=hatState_cluster k p q hp S o ho (by omega) (by omega)
    simpa [physicalCut,hS] using h

theorem W_le_Zpair (k p : ℕ) (hp : 0<p) : W k p≤Zpair k p := by
  apply Submodule.span_le.mpr
  intro f hf
  obtain ⟨q,rfl⟩:=hf
  exact hatState_zero k p q hp

noncomputable def ZtoFlux (k p : ℕ) : Z k p→ₗ[ℂ]FluxSpace (N k) (flux k p) :=
  (Z k p).subtype.codRestrict _ (fun f=>f.prop.fluxDegree)

theorem ZtoFlux_injective (k p : ℕ) : Function.Injective (ZtoFlux k p) :=
  fun _ _ h=>Subtype.ext (congrArg (fun f : FluxSpace (N k) (flux k p)=>f.val) h)

noncomputable def ZpairEquiv (k p : ℕ) : Zpair k p≃ₗ[ℂ]Z k p where
  toFun f:=⟨particleComplexEquiv (k+2) f.val,f.prop⟩
  invFun f:=⟨(particleComplexEquiv (k+2)).symm f.val,by
    change particleComplexEquiv (k+2) ((particleComplexEquiv (k+2)).symm f.val)∈Z k p
    simpa only [AlgEquiv.apply_symm_apply] using f.prop⟩
  left_inv f:=Subtype.ext ((particleComplexEquiv (k+2)).symm_apply_apply f.val)
  right_inv f:=Subtype.ext ((particleComplexEquiv (k+2)).apply_symm_apply f.val)
  map_add' f g:=Subtype.ext (map_add _ _ _)
  map_smul' r f:=Subtype.ext (map_smul _ _ _)

theorem original_W_eq_Z (k p : ℕ) (hp : 0<p) :
    W k p=Zpair k p ∧ Module.finrank ℂ (W k p)=(k+4)/2 ∧
    (∀ L : W k p→ₗ[ℂ]ℂ,∃! f : Polynomial ℂ,FQHEResearch.JainCuspSections.V (k+3) ((k+4)/2) f ∧
      ∀ q,L ⟨hatState k p q,Submodule.subset_span (Set.mem_range_self q)⟩=
        f.eval (FQHEResearch.JainCuspNormal.physicalParameter q)) := by
  classical
  let J:=(fluxCoeffEquiv (N k) (flux k p)).toLinearMap.comp (ZtoFlux k p)
  have hJ : Function.Injective J:=(fluxCoeffEquiv _ _).injective.comp (ZtoFlux_injective _ _)
  letI : FiniteDimensional ℂ (Z k p):=FiniteDimensional.of_injective J hJ
  letI : FiniteDimensional ℂ (Zpair k p):=FiniteDimensional.of_injective (ZpairEquiv k p).toLinearMap (ZpairEquiv _ _).injective
  have hZW:=W_le_Zpair k p hp
  let T : W k p→ₗ[ℂ]Zpair k p := (W k p).subtype.codRestrict _ (fun f=>hZW f.prop)
  have hT : Function.Injective T:=fun _ _ h=>Subtype.ext (congrArg (fun f : Zpair k p=>f.val) h)
  letI : FiniteDimensional ℂ (W k p):=FiniteDimensional.of_injective T hT
  have hdimZ : Module.finrank ℂ (Z k p)≤(k+4)/2 := algebraic_zero_finrank_upper _ _ _ (count_eq k) (by omega) hp
  have hdimPair : Module.finrank ℂ (Zpair k p)=Module.finrank ℂ (Z k p):=(ZpairEquiv k p).finrank_eq
  have hupper : Module.finrank ℂ (W k p)≤(k+4)/2 :=
    le_trans (LinearMap.finrank_le_finrank_of_injective hT) (by rw [hdimPair]; exact hdimZ)
  obtain ⟨hW,hcurve⟩:=actual_W_curve k p hp hupper
  have hEq : W k p=Zpair k p:=Submodule.eq_of_le_of_finrank_le hZW (by rw [hdimPair,hW]; exact hdimZ)
  exact ⟨hEq,hW,hcurve⟩

/-- Literal physical H0 zero modes with correct statistics
and actual fixed sphere flux, pulled back to the SAME
physical polynomial coordinates of original W. -/
theorem physical_kernel_iff_Z (k p : ℕ) (g : ℕ→ℝ) (hg : ∀ j,2≤j→j≤5→0<g j)
    (f : FluxSpace (N k) (flux k p)) :
    f.val∈Z k p ↔
      (∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
        (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val) ∧
      H0 p g (physicalEquiv _ _ f)=0 := by
  constructor
  · intro h
    refine ⟨h.parity,?_⟩
    apply (H0_relative_iff p g hg f).mpr
    intro S hS o ho
    have hh : 2≤S.card∧S.card≤5:=(Finset.mem_filter.mp hS).2
    have hcase : S.card=2∨S.card=3∨S.card=4∨S.card=5:=by omega
    rcases hcase with hs|hs|hs|hs
    · simpa [cutoff,hs] using h.cluster2 S o hs ho
    · simpa [cutoff,hs] using h.cluster3 S o hs ho
    · simpa [cutoff,hs] using h.cluster4 S o hs ho
    · simpa [cutoff,hs] using h.cluster5 S o hs ho
  · rintro ⟨hpar,hker⟩
    exact physical_zero_algebraic (count_eq k) g hg f hpar hker

/-- Original Eq13 full kernel equals the actual normalized
Jain parameter span (the correct fixed-statistics sector),
with the literal dimension d and Eq4 unique section
realization from independent physical electronic probes. -/
theorem original_Eq13 (k p : ℕ) (hp : 0<p) (g : ℕ→ℝ) (hg : ∀ j,2≤j→j≤5→0<g j) :
    Module.finrank ℂ (W k p)=(k+4)/2 ∧
    (∀ f : FluxSpace (N k) (flux k p),
      (particleComplexEquiv (k+2)).symm f.val∈W k p ↔
        (∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
          (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val) ∧ H0 p g (physicalEquiv _ _ f)=0) := by
  obtain ⟨hW,hdim,_⟩:=original_W_eq_Z k p hp
  refine ⟨hdim,?_⟩
  intro f
  rw [hW]
  change particleComplexEquiv (k+2) ((particleComplexEquiv (k+2)).symm f.val)∈Z k p ↔ _
  rw [AlgEquiv.apply_symm_apply]
  exact physical_kernel_iff_Z k p g hg f

end FQHEResearch.JainA02OriginalEq13
