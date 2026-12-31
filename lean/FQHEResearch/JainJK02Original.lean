import FQHEResearch.JainJK02LiteralHamiltonian
import FQHEResearch.JainJK02MatchingRegular
import FQHEResearch.JainJK02Distinct
import FQHEResearch.JainA01OriginalBoundary

open scoped BigOperators
namespace FQHEResearch.JainJK02Original
open MvPolynomial
open JainJK02LiteralHamiltonian JainJK02WeightedLower JainJK02PhysicalKernel
open JainJK02Curve JainJK02Distinct JainJK02MatchingRegular
open JainA02OriginalEq13 JainA02ActualCurve JainA02OriginalSinglet
open JainA02PhysicalH0 JainA02PhysicalHilbert JainA02RelativeIdeal JainA02FluxBasis
open JainA02FluxOperators JainA01LowerFlux JainActualPartial

/-- Exact physical electronic state at the stated actual flux,
using the proved W inclusion into the algebraic zero space. -/
noncomputable def physicalCurve (k p : ℕ) (hp : 0<p) (t : ℂ) :
    FluxSpace (N k) (flux k p) :=
  ZtoFlux k p ⟨particleComplexEquiv (k+2) (curveState k p hp t).val,
    W_le_Zpair k p hp (curveState k p hp t).prop⟩

theorem physicalCurve_val (k p : ℕ) (hp : 0<p) (t : ℂ) :
    (physicalCurve k p hp t).val=particleComplexEquiv (k+2) (curveState k p hp t).val := rfl

theorem physicalCurve_ne (k p : ℕ) (hp : 0<p) (t : ℂ) : physicalCurve k p hp t≠0 := by
  intro h
  have he := congrArg (fun f : FluxSpace (N k) (flux k p)=>f.val) h
  change particleComplexEquiv (k+2) (curveState k p hp t).val=0 at he
  have hzero : (curveState k p hp t).val=0 :=
    (particleComplexEquiv (k+2)).injective (by simpa using he)
  exact curve_nonzero_all k p hp t (Subtype.ext hzero)

noncomputable def lowerKernel (k p : ℕ) : Submodule ℂ (FluxSpace (N k) (flux k p)) :=
  LinearMap.range (ZtoFlux k p)

theorem lowerKernel_dim (k p : ℕ) (hp : 0<p) :
    Module.finrank ℂ (lowerKernel k p)=(k+4)/2 := by
  unfold lowerKernel
  rw [LinearMap.finrank_range_of_inj (ZtoFlux_injective k p),
    ← (ZpairEquiv k p).finrank_eq,← (original_W_eq_Z k p hp).1,
    (original_W_eq_Z k p hp).2.1]

theorem lowerKernel_iff (k p : ℕ) (V : ℕ→ℕ→ℝ)
    (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a)
    (f : FluxSpace (N k) (flux k p)) :
    f∈lowerKernel k p ↔
      (∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
        (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val) ∧
      weightedLower p V (physicalEquiv _ _ f)=0 := by
  have he : f∈lowerKernel k p ↔ f.val∈Z k p := by
    constructor
    · rintro ⟨w,rfl⟩
      exact w.prop
    · intro hf
      exact ⟨⟨f.val,hf⟩,Subtype.ext rfl⟩
  rw [he,weightedLower_zero_iff p V hV]
  exact physical_kernel_iff_Z k p (fun _=>1) (by intros; norm_num) f

theorem lowerKernel_singlet (k p : ℕ) (hp : 0<p) (V : ℕ→ℕ→ℝ)
    (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a)
    (f : FluxSpace (N k) (flux k p)) (hf : f∈lowerKernel k p) :
    raiseFlux Finset.univ f=0 ∧ zFlux Finset.univ f=0 ∧ lowerFlux Finset.univ f=0 := by
  obtain ⟨hpar,h0⟩:=(lowerKernel_iff k p V hV f).mp hf
  exact original_zero_modes_singlet k p hp (fun _=>1) (by intros; norm_num) f hpar
    ((weightedLower_zero_iff p V hV _).mp h0)

theorem physicalCurve_selected (k p : ℕ) (hp : 0<p) (t : ℝ) (ht : 3≤t) (hu : t≤4)
    (V : ℕ→ℕ→ℝ) (g6 : ℝ)
    (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a) (hg6 : 0<g6) :
    literalH p (t:ℂ) V g6 (physicalEquiv _ _ (physicalCurve k p hp t))=0 := by
  have hmem : physicalCurve k p hp t∈lowerKernel k p := by
    unfold physicalCurve lowerKernel
    exact LinearMap.mem_range.mpr ⟨_,rfl⟩
  have hpar:=((lowerKernel_iff k p V hV _).mp hmem).1
  exact (literalH_curve_line k p hp t ht hu V g6 hV hg6 _ hpar).mpr
    ⟨1,by rw [physicalCurve_val,one_smul]⟩

theorem literalH_lower_flux (k p m : ℕ) (hp : 0<p) (hm : m<flux k p)
    (t : ℂ) (V : ℕ→ℕ→ℝ) (g6 : ℝ)
    (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a) (hg6 : 0<g6)
    (f : FluxSpace (N k) m)
    (hpar : ∀ σ:Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val)
    (hz : literalH p t V g6 (physicalEquiv _ _ f)=0) : f=0 := by
  have he := (literalH_kernel_eq p t V g6 hV hg6 _).mp hz
  have h0 := ((physicalHAt_zero_iff p t (fun _=>1) g6 (by intros; norm_num) hg6 _).mp he).1
  exact original_lower_flux_no_zero k p m hp hm (fun _=>1) (by intros; norm_num) f hpar h0

end FQHEResearch.JainJK02Original
