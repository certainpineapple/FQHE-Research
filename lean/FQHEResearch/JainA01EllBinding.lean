import FQHEResearch.JainA01OriginalLocalBinding
import FQHEResearch.JainA01DirectionalQ

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA01EllBinding
open FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA01DirectionalQ
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainActualPartial
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainCuspNormal

theorem target_param_eq (p : ℕ) (hp : 0<p) : physicalParameter (p-1)=3+1/(p:ℂ) := by
  unfold physicalParameter
  have h : ((p-1:ℕ):ℂ)+1=(p:ℂ):=by exact_mod_cast Nat.sub_add_cancel (by omega : 1≤p)
  rw [h]

/-- Literal Eq22 equality over complex electronic amplitudes.
The reduction A,B,C is the already actual E=-4A choice. -/
theorem complex_eq22 (p : ℕ) (hp : 0<p) (a00 a01 a11 : ℂ) :
    let t:=physicalParameter (p-1)
    (p:ℂ)^2*(16*(t-1)*a00+(12*t-8)*(a01+((p:ℂ)+1)*a00)+
      t^2*(a11+((p:ℂ)+1)*a01-4*((p:ℂ)+1)*a00))=
      (3*(p:ℂ)+1)^2*a11+(9*(p:ℂ)^3+43*(p:ℂ)^2+19*(p:ℂ)+1)*a01-
        4*((p:ℂ)-1)^2*(2*(p:ℂ)+1)*a00 := by
  dsimp only
  rw [target_param_eq p hp]
  have hn : (p:ℂ)≠0:=by exact_mod_cast hp.ne'
  field_simp [hn]
  <;> ring

/-- Original full electronic targetMeasure equals the actual
six-particle coefficient Riesz functional on the physical slice,
with the exact nonzero p² factor of Eq22. -/
theorem ell_slice_eq_targetMeasure (k p : ℕ) (hp : 0<p) (w : W k p)
    (f : FluxSpace (N k) (flux k p))
    (hf : f.val=particleComplexEquiv (k+2) w.val)
    (v : Block (k+3) false→Fin (flux k p+1)) :
    ellLocal p (flux k p) (spectatorExtractH (initialSplit k) v (physicalEquiv _ _ f))=
      (p:ℂ)^2*targetMeasure k p (fun i=>(v i).val) w := by
  unfold ellLocal
  rw [spectatorExtractH_apply,LinearEquiv.symm_apply_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp only [← coeffW_eq_slice k p w f hf]
  unfold targetMeasure measureB measureC measureA
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  have h:=complex_eq22 p hp (coeffW k p (fun i=>(v i).val) false false w)
    (coeffW k p (fun i=>(v i).val) false true w) (coeffW k p (fun i=>(v i).val) true true w)
  dsimp only at h
  simp [ellWeight]
  linear_combination -h

theorem targetMeasure_outside_cap (k p : ℕ) (w : W k p)
    (f : FluxSpace (N k) (flux k p)) (hf : f.val=particleComplexEquiv (k+2) w.val)
    (m : Block (k+3) false→ℕ) (i : Block (k+3) false) (hi : flux k p<m i) :
    targetMeasure k p m w=0 := by
  unfold targetMeasure measureB measureC measureA
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    coeffW_outside_cap k p w f hf m _ _ i hi,mul_zero,add_zero,sub_zero]

theorem all_initial_ell_iff (k p : ℕ) (hp : 0<p) (w : W k p)
    (f : FluxSpace (N k) (flux k p)) (hf : f.val=particleComplexEquiv (k+2) w.val) :
    (∀ v : Block (k+3) false→Fin (flux k p+1),
      ellLocal p (flux k p) (spectatorExtractH (initialSplit k) v (physicalEquiv _ _ f))=0) ↔
    ∀ m : Block (k+3) false→ℕ,targetMeasure k p m w=0 := by
  constructor
  · intro hv m
    by_cases h : ∀ i,m i≤flux k p
    · let v : Block (k+3) false→Fin (flux k p+1):=fun i=>⟨m i,by have hi:=h i; omega⟩
      have he:=hv v
      rw [ell_slice_eq_targetMeasure k p hp w f hf] at he
      change (p:ℂ)^2*targetMeasure k p m w=0 at he
      have hn : (p:ℂ)≠0:=by exact_mod_cast hp.ne'
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)
    · obtain ⟨i,hi⟩:=not_forall.mp h
      exact targetMeasure_outside_cap k p w f hf m i (by omega)
  · intro hm v
    rw [ell_slice_eq_targetMeasure k p hp w f hf v,hm,mul_zero]

/-- Two ordered six/spectator frames of the same full physical
N+1 labels differ by an actual full particle permutation. -/
def compareFrame {N : ℕ} {J J' : Type*} (e : Fin (N+1)≃Fin 6⊕J)
    (e' : Fin (N+1)≃Fin 6⊕J') (τ : J≃J') : Equiv.Perm (Fin (N+1)) :=
  e.trans ((Equiv.sumCongr (Equiv.refl (Fin 6)) τ).trans e'.symm)

theorem cfgPull_compare {N M : ℕ} {J J' : Type*}
    (e : Fin (N+1)≃Fin 6⊕J) (e' : Fin (N+1)≃Fin 6⊕J') (τ : J≃J')
    [Fintype J] [Fintype J'] (u : Config 5 M) (v : J'→Fin (M+1)) :
    cfgPull (compareFrame e e' τ) (mergeCfg e' u v)=mergeCfg e u (v∘τ) := by
  funext i
  cases h:e i <;> simp [cfgPull,compareFrame,mergeCfg,h,Function.comp_apply]

theorem spectatorExtract_compare {N M : ℕ} {J J' : Type*} [Fintype J] [Fintype J']
    (e : Fin (N+1)≃Fin 6⊕J) (e' : Fin (N+1)≃Fin 6⊕J') (τ : J≃J')
    (v:J'→Fin (M+1)) (f : FluxSpace N M) :
    spectatorExtract e' v (permFlux (compareFrame e e' τ) f)=spectatorExtract e (v∘τ) f := by
  apply coeffVector_injective
  funext u
  rw [spectatorExtract_coeff,permFlux_coeff,cfgPull_compare,spectatorExtract_coeff]

theorem ellLocal_smul (p M : ℕ) (a : ℂ) (x : H 5 M) :
    ellLocal p M (a•x)=a*ellLocal p M x := by
  rw [← rawLocalRiesz_inner,← rawLocalRiesz_inner,inner_smul_right]

/-- Every actual globally correct-statistics state has the same
zero-test property for any frame, so one actual six-particle
direction works for every cluster in the Hamiltonian. -/
theorem all_ell_frames {N M p : ℕ} {J J' : Type*} [Fintype J] [Fintype J']
    (e : Fin (N+1)≃Fin 6⊕J) (e' : Fin (N+1)≃Fin 6⊕J')
    (f : FluxSpace N M)
    (hpar : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P N)^(p-1))*f.val) :
    (∀ v:J→Fin (M+1),ellLocal p M (spectatorExtractH e v (physicalEquiv _ _ f))=0) →
    (∀ v:J'→Fin (M+1),ellLocal p M (spectatorExtractH e' v (physicalEquiv _ _ f))=0) := by
  intro h v
  have hc : Fintype.card J=Fintype.card J' := by
    have h1:=Fintype.card_congr e
    have h2:=Fintype.card_congr e'
    simp only [Fintype.card_fin,Fintype.card_sum] at h1 h2
    omega
  let τ := Fintype.equivOfCardEq hc
  let σ := compareFrame e e' τ
  let a : ℂ := (((Equiv.Perm.sign σ:ℤ):ℂ)^(p-1))
  have ha : a≠0 := by
    unfold a
    apply pow_ne_zero
    exact_mod_cast (Units.ne_zero (Equiv.Perm.sign σ))
  have he:=spectatorExtract_compare e e' τ v f
  change spectatorExtract e' v (permFlux σ f)=_ at he
  rw [permFlux_of_parity f hpar σ,map_smul] at he
  change a•spectatorExtract e' v f=spectatorExtract e (v∘τ) f at he
  have hH:=congrArg (physicalEquiv 5 M) he
  rw [map_smul] at hH
  have hH' : a•spectatorExtractH e' v (physicalEquiv N M f)=
      spectatorExtractH e (v∘τ) (physicalEquiv N M f) := by
    simpa only [spectatorExtractH_apply] using hH
  have hel:=congrArg (ellLocal p M) hH'
  change ellLocal p M (a•spectatorExtractH e' v (physicalEquiv N M f))=
      ellLocal p M (spectatorExtractH e (v∘τ) (physicalEquiv N M f)) at hel
  rw [ellLocal_smul,h (v∘τ)] at hel
  exact (mul_eq_zero.mp hel).resolve_left ha

end FQHEResearch.JainA01EllBinding
