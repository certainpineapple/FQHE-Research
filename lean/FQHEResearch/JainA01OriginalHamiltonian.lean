import FQHEResearch.JainA01EllBinding
import FQHEResearch.JainFourCommonFlux
import FQHEResearch.JainA02OriginalSixEmpty
import FQHEResearch.JainA02OriginalSinglet

open MvPolynomial Equiv
open scoped BigOperators
namespace FQHEResearch.JainA01OriginalHamiltonian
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

def partitionS {N : ℕ} (S : Finset (Fin (N+1))) :
    Fin (N+1)≃{i // i∈S}⊕{i // i∉S} where
  toFun i:=if h:i∈S then Sum.inl ⟨i,h⟩ else Sum.inr ⟨i,h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv i:=by by_cases h:i∈S <;> simp [h]
  right_inv i:=by rcases i with i|i <;> simp [i.prop]

noncomputable def chooseInside {N : ℕ} (S : Finset (Fin (N+1))) (h : S.card=6) :
    {i // i∈S}≃Fin 6 :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_fin,h])

/-- Each actual subset appears with one fixed labelling. The
kernel is independent of this choice on physical statistics states. -/
noncomputable def frameFor {N : ℕ} (S : Finset (Fin (N+1))) (h : S.card=6) :
    Fin (N+1)≃Fin 6⊕{i // i∉S} :=
  (partitionS S).trans (Equiv.sumCongr (chooseInside S h) (Equiv.refl _))

theorem frame_clusterSet {N : ℕ} (S : Finset (Fin (N+1))) (h : S.card=6) :
    clusterSet (frameFor S h)=S := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,_,hj⟩:=Finset.mem_map.mp hi
    change (frameFor S h).symm (Sum.inl j)=i at hj
    have hval : (frameFor S h).symm (Sum.inl j)=((chooseInside S h).symm j).val:=rfl
    rw [hval] at hj
    exact hj ▸ ((chooseInside S h).symm j).prop
  · intro hi
    apply Finset.mem_map.mpr
    refine ⟨chooseInside S h ⟨i,hi⟩,Finset.mem_univ _,?_⟩
    change ((chooseInside S h).symm (chooseInside S h ⟨i,hi⟩)).val=i
    rw [Equiv.symm_apply_apply]

noncomputable def QAt {N M : ℕ} (p : ℕ) (S : Finset (Fin (N+1))) : H N M→ₗ[ℂ]H N M:=
  if h:S.card=6 then directionalQ (frameFor S h) p M else 0

/-- Original Eq24 with every actual six-subset counted exactly
once; nonexistent subsets have zero contribution. -/
noncomputable def originalH {N M : ℕ} (p : ℕ) (g : ℕ→ℝ) (g6 : ℝ) : H N M→ₗ[ℂ]H N M :=
  H0 p g+∑ S:Finset (Fin (N+1)),(g6:ℂ)•QAt (M:=M) p S

theorem QAt_expectation {N M : ℕ} (p : ℕ) (S : Finset (Fin (N+1))) (x : H N M) :
    (@inner ℂ _ _ x (QAt p S x)).re=‖QAt p S x‖^2 := by
  unfold QAt
  split
  · exact directionalQ_expectation _ _ _ _
  · simp

theorem originalH_expectation {N M : ℕ} (p : ℕ) (g : ℕ→ℝ) (g6 : ℝ) (x : H N M) :
    (@inner ℂ _ _ x (originalH p g g6 x)).re=
      (∑ S∈activeClusters N,g S.card*‖lowProjector S (cutoff p S.card) x‖^2)+
      ∑ S:Finset (Fin (N+1)),g6*‖QAt p S x‖^2 := by
  unfold originalH
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,inner_add_right,
    inner_sum,inner_smul_right,smul_eq_mul,Complex.add_re,H0_expectation,Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,QAt_expectation]

theorem originalH_zero_iff {N M : ℕ} (p : ℕ) (g : ℕ→ℝ) (g6 : ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (hg6 : 0<g6) (x : H N M) :
    originalH p g g6 x=0 ↔ H0 p g x=0 ∧ ∀ S:Finset (Fin (N+1)),QAt p S x=0 := by
  constructor
  · intro hx
    have he:=originalH_expectation p g g6 x
    rw [hx,inner_zero_right,Complex.zero_re] at he
    have h0n : ∀ T∈activeClusters N,0≤g T.card*‖lowProjector (M:=M) T (cutoff p T.card) x‖^2 := by
      intro T hT
      have ht:2≤T.card∧T.card≤5:=(Finset.mem_filter.mp hT).2
      exact mul_nonneg (hg _ ht.1 ht.2).le (sq_nonneg _)
    have h6n : ∀ T:Finset (Fin (N+1)),0≤g6*‖QAt p T x‖^2 :=
      fun _=>mul_nonneg hg6.le (sq_nonneg _)
    have h0 : (∑ S∈activeClusters N,g S.card*‖lowProjector S (cutoff p S.card) x‖^2)=0 := by
      have hn := Finset.sum_nonneg h0n
      have hn6 : 0≤∑ S : Finset (Fin (N+1)),g6*‖QAt p S x‖^2 :=
        Finset.sum_nonneg (fun S _=>h6n S)
      linarith
    have h6 : (∑ S:Finset (Fin (N+1)),g6*‖QAt p S x‖^2)=0 := by linarith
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
    unfold originalH
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,h0]
    rw [zero_add]
    exact Finset.sum_eq_zero (fun S _=>by rw [h6 S,smul_zero])

/-- For an actual correct-statistics H0 zero mode at target flux,
all chosen six-subset direction penalties are zero iff the
literal leading-six coefficient tests of the first six are zero. -/
theorem all_Q_iff_initial (k p : ℕ) (hp : 0<p) (g : ℕ→ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (f : FluxSpace (N k) (flux k p))
    (hpar : ∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val)
    (h0 : H0 p g (physicalEquiv _ _ f)=0) :
    (∀ S:Finset (Fin (N k+1)),QAt p S (physicalEquiv _ _ f)=0) ↔
      (∀ v:Block (k+3) false→Fin (flux k p+1),
        ellLocal p (flux k p) (spectatorExtractH (initialSplit k) v (physicalEquiv _ _ f))=0) := by
  have hR := (original_zero_modes_singlet k p hp g hg f hpar h0).1
  have Qbind (S : Finset (Fin (N k+1))) (hS : S.card=6) :
      QAt p S (physicalEquiv _ _ f)=0 ↔
      ∀ v:{i // i∉S}→Fin (flux k p+1),
        ellLocal p (flux k p) (spectatorExtractH (frameFor S hS) v (physicalEquiv _ _ f))=0 := by
    have hz:=original_six_channels_empty k p hp g hg f hpar h0 S hS
    obtain ⟨o,ho⟩:=Finset.card_pos.mp (by omega : 0<S.card)
    have hrel:=(lowProjector_zero_iff S o ho (sixCut p) f).mp hz
    have hhigh : physicalEquiv (N k) (flux k p) f∈highRelativeSpan S (sixCut p) := by
      rw [← relative_equals_highest_sectors S o ho]
      exact (relativeH_mem S o (sixCut p) f).mpr hrel
    unfold QAt
    rw [dif_pos hS]
    exact directionalQ_ell_iff (frameFor S hS) p (flux k p) hp f hR hpar
      (by rw [frame_clusterSet]; exact hhigh)
  constructor
  · intro h
    let S:=clusterSet (initialSplit k)
    have hs : S.card=6:=clusterSet_card _
    exact all_ell_frames (frameFor S hs) (initialSplit k) f hpar ((Qbind S hs).mp (h S))
  · intro h S
    by_cases hS:S.card=6
    · exact (Qbind S hS).mpr (all_ell_frames (initialSplit k) (frameFor S hS) f hpar h)
    · simp [QAt,hS]

/-- Original Eq31 on the actual normalized electronic family,
not merely on the abstract parameter space. -/
theorem originalH_hat_line (k p : ℕ) (hp : 0<p) (g : ℕ→ℝ) (g6 : ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (hg6 : 0<g6)
    (f : FluxSpace (N k) (flux k p))
    (hpar : ∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val) :
    originalH p g g6 (physicalEquiv _ _ f)=0 ↔
      ∃ a:ℂ,f.val=a•particleComplexEquiv (k+2) (hatState k p (p-1)) := by
  rw [originalH_zero_iff p g g6 hg hg6]
  constructor
  · rintro ⟨h0,hQ⟩
    let w : W k p:=⟨(particleComplexEquiv (k+2)).symm f.val,
      ((original_Eq13 k p hp g hg).2 f).mpr ⟨hpar,h0⟩⟩
    have hf : f.val=particleComplexEquiv (k+2) w.val:=
      ((particleComplexEquiv (k+2)).apply_symm_apply f.val).symm
    have ht := (all_Q_iff_initial k p hp g hg f hpar h0).mp hQ
    have hm := (all_initial_ell_iff k p hp w f hf).mp ht
    obtain ⟨a,ha⟩:=(common_zero_line k p hp w).mp hm
    have he := congrArg (fun x:W k p=>particleComplexEquiv (k+2) x.val) ha
    change particleComplexEquiv (k+2) w.val=particleComplexEquiv (k+2)
      (a•(hatState k p (p-1))) at he
    rw [map_smul,← hf] at he
    exact ⟨a,he⟩
  · rintro ⟨a,ha⟩
    have hw : (particleComplexEquiv (k+2)).symm f.val∈W k p := by
      rw [ha,map_smul,AlgEquiv.symm_apply_apply]
      exact (W k p).smul_mem a (Submodule.subset_span (Set.mem_range_self (p-1)))
    have h0:=(((original_Eq13 k p hp g hg).2 f).mp hw).2
    let w : W k p:=⟨(particleComplexEquiv (k+2)).symm f.val,hw⟩
    have hf : f.val=particleComplexEquiv (k+2) w.val:=
      ((particleComplexEquiv (k+2)).apply_symm_apply f.val).symm
    have hline : w=a•stateVec k p (p-1) := by
      apply Subtype.ext
      change (particleComplexEquiv (k+2)).symm f.val=a•hatState k p (p-1)
      rw [ha,map_smul,AlgEquiv.symm_apply_apply]
    have ht := (common_zero_line k p hp w).mpr ⟨a,hline⟩
    exact ⟨h0,(all_Q_iff_initial k p hp g hg f hpar h0).mpr ((all_initial_ell_iff k p hp w f hf).mpr ht)⟩

noncomputable def physicalNative (k p : ℕ) : P (N k) :=
  particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom
    (unshiftedProjectedPolynomial (k+3) p (physicalM (k+3) p)))

theorem hat_eq_native (k p : ℕ) (hp : 0<p) :
    particleComplexEquiv (k+2) (hatState k p (p-1))=
      (normScale k p (p-1):ℂ)•physicalNative k p := by
  have hq : p-1+1=p:=by omega
  have hP : commonP k p (p-1)=unshiftedProjectedPolynomial (k+3) p (physicalM (k+3) p) := by
    unfold commonP
    rw [hq,← nativeResidual_spec k p]
  unfold hatState
  rw [map_smul]
  change (normScale k p (p-1):ℂ)•particleComplexEquiv (k+2)
    (MvPolynomial.map Complex.ofRealHom (commonP k p (p-1)))=_
  rw [hP]
  rfl

theorem native_normScale_ne (k p : ℕ) (hp : 0<p) : normScale k p (p-1)≠0 := by
  unfold normScale commonP
  have hq : p-1+1=p:=by omega
  rw [hq]
  have hroot:=actual_any_target_root_ne k p p hp hp _ (nativeResidual_spec k p)
  have hpR : 0<(p:ℝ):=by exact_mod_cast hp
  have hparam : parameter (p:ℝ)≠0 := by unfold parameter; positivity
  exact div_ne_zero (pow_ne_zero _ hparam) hroot

/-- Literal Eq31: the actual physical projected Jain p state is
the unique zero-mode line of the actual Eq24 positive Hamiltonian. -/
theorem original_Eq31 (k p : ℕ) (hp : 0<p) (g : ℕ→ℝ) (g6 : ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (hg6 : 0<g6)
    (f : FluxSpace (N k) (flux k p))
    (hpar : ∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val) :
    originalH p g g6 (physicalEquiv _ _ f)=0 ↔∃ a:ℂ,f.val=a•physicalNative k p := by
  rw [originalH_hat_line k p hp g g6 hg hg6 f hpar]
  constructor
  · rintro ⟨a,ha⟩
    rw [hat_eq_native k p hp,smul_smul] at ha
    exact ⟨_,ha⟩
  · rintro ⟨a,ha⟩
    have hn : (normScale k p (p-1):ℂ)≠0:=by exact_mod_cast native_normScale_ne k p hp
    refine ⟨a/(normScale k p (p-1):ℂ),?_⟩
    rw [hat_eq_native k p hp,smul_smul,div_mul_cancel₀ _ hn]
    exact ha

theorem originalH_lower_flux (k p m : ℕ) (hp : 0<p) (hm : m<flux k p)
    (g : ℕ→ℝ) (g6 : ℝ) (hg : ∀ j,2≤j→j≤5→0<g j) (hg6 : 0<g6)
    (f : FluxSpace (N k) m)
    (hpar : ∀ σ:Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val)
    (hz : originalH p g g6 (physicalEquiv _ _ f)=0) : f=0 :=
  original_lower_flux_no_zero k p m hp hm g hg f hpar ((originalH_zero_iff p g g6 hg hg6 _).mp hz).1

end FQHEResearch.JainA01OriginalHamiltonian
