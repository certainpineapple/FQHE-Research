import FQHEResearch.JainA02OriginalSinglet

namespace FQHEResearch.JainA02OriginalSixEmpty
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainActualPartial
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0

/-- Every actual W polynomial has vanishing order at least
the precise original six threshold 15p+3 at every six
particle arbitrary common center, inherited linearly from the
actual normalized projected electronic family. -/
theorem W_six_relative (k p : ℕ) (hp : 0<p) (F : JainActualPartial.CPoly (k+3)) (hF : F∈W k p)
    (S : Finset (Fin (N k+1))) (o : Fin (N k+1)) (ho : o∈S) (hS : S.card=6) :
    particleComplexEquiv (k+2) F∈relativeIdeal o S (15*p+3) := by
  induction hF using Submodule.span_induction with
  | mem f hf=>
    obtain ⟨q,rfl⟩:=hf
    have h:=hatState_cluster k p q hp S o ho (by omega) (by omega)
    simpa [physicalCut,hS] using h
  | zero=>rw [map_zero]; exact Ideal.zero_mem _
  | add f g hf hg hF hG=>rw [map_add]; exact Ideal.add_mem _ hF hG
  | smul r f hf hF=>
    rw [map_smul,Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ hF

/-- Original ancillary conclusion: every physical H0 zero
mode has no six-body angular channel below s=15p+3. All
multiplicities are excluded by the actual orthogonal projector. -/
theorem original_six_channels_empty (k p : ℕ) (hp : 0<p) (g : ℕ→ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (f : FluxSpace (N k) (flux k p))
    (hpar : ∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val)
    (hzero : H0 p g (physicalEquiv _ _ f)=0)
    (S : Finset (Fin (N k+1))) (hS : S.card=6) :
    lowProjector S (15*p+3) (physicalEquiv _ _ f)=0 := by
  have hf:=((original_Eq13 k p hp g hg).2 f).mpr ⟨hpar,hzero⟩
  obtain ⟨o,ho⟩:=Finset.card_pos.mp (by omega : 0<S.card)
  have h := W_six_relative k p hp ((particleComplexEquiv (k+2)).symm f.val) hf S o ho hS
  rw [AlgEquiv.apply_symm_apply] at h
  exact (lowProjector_zero_iff S o ho _ f).mpr h

end FQHEResearch.JainA02OriginalSixEmpty
