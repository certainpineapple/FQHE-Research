import FQHEResearch.JainJK02EllBindingAt
import FQHEResearch.JainJK02CommonLine
import FQHEResearch.JainA01OriginalHamiltonian

open MvPolynomial Equiv
open scoped BigOperators
namespace FQHEResearch.JainJK02PhysicalKernel
open FQHEResearch.JainA01OriginalHamiltonian JainJK02RieszAt JainJK02DirectionalAt
open JainJK02EllBindingAt JainJK02CommonLine JainJK02Curve
open FQHEResearch.JainA01EllBinding
open FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA01CommonZeroLine
open FQHEResearch.JainA01LowerFlux
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02OriginalEq4
open FQHEResearch.JainA02OriginalSinglet
open FQHEResearch.JainA02OriginalSixEmpty
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainActualPartial
open FQHEResearch.JainAnyTargetActual
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainLocalTransfer
open FQHEResearch.JainCalibrationActual
open FQHEResearch.JainSixVandermondeSplit

noncomputable def QAtT {N M : ℕ} (p : ℕ) (t : ℂ) (S : Finset (Fin (N+1))) : H N M→ₗ[ℂ]H N M:=
  if h:S.card=6 then directionalQAt (frameFor S h) p M t else 0

/-- Uniform-strength lower-channel physical projector sum and the
actual whole-six-multiplet projection. Exact equality of kernels
with the manuscript's separately weighted angular sectors remains
an additional bridge; no equality of numerical energies is asserted. -/
noncomputable def physicalHAt {N M : ℕ} (p : ℕ) (t : ℂ) (g : ℕ→ℝ) (g6 : ℝ) : H N M→ₗ[ℂ]H N M :=
  H0 p g+∑ S:Finset (Fin (N+1)),(g6:ℂ)•QAtT (M:=M) p t S

theorem QAtT_expectation {N M : ℕ} (p : ℕ) (t : ℂ) (S : Finset (Fin (N+1))) (x : H N M) :
    (@inner ℂ _ _ x (QAtT p t S x)).re=‖QAtT p t S x‖^2 := by
  unfold QAtT
  split
  · exact directionalQAt_expectation _ _ _ _ _
  · simp

theorem physicalHAt_expectation {N M : ℕ} (p : ℕ) (t : ℂ) (g : ℕ→ℝ) (g6 : ℝ) (x : H N M) :
    (@inner ℂ _ _ x (physicalHAt p t g g6 x)).re=
      (∑ S∈activeClusters N,g S.card*‖lowProjector S (cutoff p S.card) x‖^2)+
      ∑ S:Finset (Fin (N+1)),g6*‖QAtT p t S x‖^2 := by
  unfold physicalHAt
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,inner_add_right,
    inner_sum,inner_smul_right,smul_eq_mul,Complex.add_re,H0_expectation,Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,QAtT_expectation]

theorem physicalHAt_zero_iff {N M : ℕ} (p : ℕ) (t : ℂ) (g : ℕ→ℝ) (g6 : ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (hg6 : 0<g6) (x : H N M) :
    physicalHAt p t g g6 x=0 ↔ H0 p g x=0 ∧ ∀ S:Finset (Fin (N+1)),QAtT p t S x=0 := by
  constructor
  · intro hx
    have he:=physicalHAt_expectation p t g g6 x
    rw [hx,inner_zero_right,Complex.zero_re] at he
    have h0n : ∀ T∈activeClusters N,0≤g T.card*‖lowProjector (M:=M) T (cutoff p T.card) x‖^2 := by
      intro T hT
      have ht:2≤T.card∧T.card≤5:=(Finset.mem_filter.mp hT).2
      exact mul_nonneg (hg _ ht.1 ht.2).le (sq_nonneg _)
    have h6n : ∀ T:Finset (Fin (N+1)),0≤g6*‖QAtT p t T x‖^2 :=
      fun _=>mul_nonneg hg6.le (sq_nonneg _)
    have h0 : (∑ S∈activeClusters N,g S.card*‖lowProjector S (cutoff p S.card) x‖^2)=0 := by
      have hn := Finset.sum_nonneg h0n
      have hn6 : 0≤∑ S : Finset (Fin (N+1)),g6*‖QAtT p t S x‖^2 :=
        Finset.sum_nonneg (fun S _=>h6n S)
      linarith
    have h6 : (∑ S:Finset (Fin (N+1)),g6*‖QAtT p t S x‖^2)=0 := by linarith
    refine ⟨?_,?_⟩
    · apply (H0_zero_iff p g hg x).mpr
      intro S hS
      have hl:=Finset.single_le_sum h0n hS
      rw [h0] at hl
      have hz:=le_antisymm hl (h0n S hS)
      have hs : 2≤S.card∧S.card≤5:=(Finset.mem_filter.mp hS).2
      exact norm_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (ne_of_gt (hg _ hs.1 hs.2))))
    · intro S
      have hl:=Finset.single_le_sum (fun T (_:T∈Finset.univ)=>h6n T) (Finset.mem_univ S)
      rw [h6] at hl
      have hz:=le_antisymm hl (h6n S)
      exact norm_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hg6.ne'))
  · rintro ⟨h0,h6⟩
    unfold physicalHAt
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,h0]
    rw [zero_add]
    exact Finset.sum_eq_zero (fun S _=>by rw [h6 S,smul_zero])

/-- For an actual correct-statistics H0 zero mode at target flux,
all chosen six-subset direction penalties are zero iff the
literal leading-six coefficient tests of the first six are zero. -/
theorem all_Q_iff_initialAt (k p : ℕ) (hp : 0<p) (t : ℂ) (g : ℕ→ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (f : FluxSpace (N k) (flux k p))
    (hpar : ∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val)
    (h0 : H0 p g (physicalEquiv _ _ f)=0) :
    (∀ S:Finset (Fin (N k+1)),QAtT p t S (physicalEquiv _ _ f)=0) ↔
      (∀ v:Block (k+3) false→Fin (flux k p+1),
        ellLocalAt p (flux k p) t (spectatorExtractH (initialSplit k) v (physicalEquiv _ _ f))=0) := by
  have hR := (original_zero_modes_singlet k p hp g hg f hpar h0).1
  have Qbind (S : Finset (Fin (N k+1))) (hS : S.card=6) :
      QAtT p t S (physicalEquiv _ _ f)=0 ↔
      ∀ v:{i // i∉S}→Fin (flux k p+1),
        ellLocalAt p (flux k p) t (spectatorExtractH (frameFor S hS) v (physicalEquiv _ _ f))=0 := by
    have hz:=original_six_channels_empty k p hp g hg f hpar h0 S hS
    obtain ⟨o,ho⟩:=Finset.card_pos.mp (by omega : 0<S.card)
    have hrel:=(lowProjector_zero_iff S o ho (sixCut p) f).mp hz
    have hhigh : physicalEquiv (N k) (flux k p) f∈highRelativeSpan S (sixCut p) := by
      rw [← relative_equals_highest_sectors S o ho]
      exact (relativeH_mem S o (sixCut p) f).mpr hrel
    unfold QAtT
    rw [dif_pos hS]
    exact directionalQAt_ell_iff (frameFor S hS) p (flux k p) t hp f hR hpar
      (by rw [frame_clusterSet]; exact hhigh)
  constructor
  · intro h
    let S:=clusterSet (initialSplit k)
    have hs : S.card=6:=clusterSet_card _
    exact all_ell_framesAt t (frameFor S hs) (initialSplit k) f hpar ((Qbind S hs).mp (h S))
  · intro h S
    by_cases hS:S.card=6
    · exact (Qbind S hS).mpr (all_ell_framesAt t (initialSplit k) (frameFor S hS) f hpar h)
    · simp [QAtT,hS]

/-- Actual varying-parameter magnetic projector kernel line.
The literal matching-expression and separately weighted lower-sector
kernel bridges remain to be proved before original JK02 acceptance. -/
theorem physicalH_curve_line (k p : ℕ) (hp : 0<p) (t : ℂ) (g : ℕ→ℝ) (g6 : ℝ) (ht : t≠0) (hn : 12*t-8≠0)
    (hg : ∀ j,2≤j→j≤5→0<g j) (hg6 : 0<g6)
    (f : FluxSpace (N k) (flux k p))
    (hpar : ∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val) :
    physicalHAt p t g g6 (physicalEquiv _ _ f)=0 ↔
      ∃ a:ℂ,f.val=a•particleComplexEquiv (k+2) (curveState k p hp t).val := by
  rw [physicalHAt_zero_iff p t g g6 hg hg6]
  constructor
  · rintro ⟨h0,hQ⟩
    let w : W k p:=⟨(particleComplexEquiv (k+2)).symm f.val,
      ((original_Eq13 k p hp g hg).2 f).mpr ⟨hpar,h0⟩⟩
    have hf : f.val=particleComplexEquiv (k+2) w.val:=
      ((particleComplexEquiv (k+2)).apply_symm_apply f.val).symm
    have htest := (all_Q_iff_initialAt k p hp t g hg f hpar h0).mp hQ
    have hm := (all_initial_ell_iffAt k p hp t w f hf).mp htest
    obtain ⟨a,ha⟩:=(common_zero_lineAt k p hp t ht hn w).mp hm
    have he := congrArg (fun x:W k p=>particleComplexEquiv (k+2) x.val) ha
    change particleComplexEquiv (k+2) w.val=particleComplexEquiv (k+2)
      (a•(curveState k p hp t).val) at he
    rw [map_smul,← hf] at he
    exact ⟨a,he⟩
  · rintro ⟨a,ha⟩
    have hw : (particleComplexEquiv (k+2)).symm f.val∈W k p := by
      rw [ha,map_smul,AlgEquiv.symm_apply_apply]
      exact (W k p).smul_mem a (curveState k p hp t).prop
    have h0:=(((original_Eq13 k p hp g hg).2 f).mp hw).2
    let w : W k p:=⟨(particleComplexEquiv (k+2)).symm f.val,hw⟩
    have hf : f.val=particleComplexEquiv (k+2) w.val:=
      ((particleComplexEquiv (k+2)).apply_symm_apply f.val).symm
    have hline : w=a•curveState k p hp t := by
      apply Subtype.ext
      change (particleComplexEquiv (k+2)).symm f.val=a•(curveState k p hp t).val
      rw [ha,map_smul,AlgEquiv.symm_apply_apply]
    have htest := (common_zero_lineAt k p hp t ht hn w).mpr ⟨a,hline⟩
    exact ⟨h0,(all_Q_iff_initialAt k p hp t g hg f hpar h0).mpr ((all_initial_ell_iffAt k p hp t w f hf).mpr htest)⟩

end FQHEResearch.JainJK02PhysicalKernel
