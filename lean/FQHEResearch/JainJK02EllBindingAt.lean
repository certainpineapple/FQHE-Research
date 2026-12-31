import FQHEResearch.JainJK02DirectionalAt
import FQHEResearch.JainJK02NormalAt
import FQHEResearch.JainA01EllBinding

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainJK02EllBindingAt
open FQHEResearch.JainA01EllBinding JainJK02RieszAt JainJK02NormalAt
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

theorem ell_slice_eq_rowAt (k p : ℕ) (hp : 0<p) (t : ℂ) (w : W k p)
    (f : FluxSpace (N k) (flux k p))
    (hf : f.val=particleComplexEquiv (k+2) w.val)
    (v : Block (k+3) false→Fin (flux k p+1)) :
    ellLocalAt p (flux k p) t (spectatorExtractH (initialSplit k) v (physicalEquiv _ _ f))=
      rowAt k p t (fun i=>(v i).val) w := by
  unfold ellLocalAt
  rw [spectatorExtractH_apply,LinearEquiv.symm_apply_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp only [← coeffW_eq_slice k p w f hf]
  unfold rowAt measureB measureC measureA
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  simp [ellWeightAt]
  <;> ring

theorem rowAt_outside_cap (k p : ℕ) (t : ℂ) (w : W k p)
    (f : FluxSpace (N k) (flux k p)) (hf : f.val=particleComplexEquiv (k+2) w.val)
    (m : Block (k+3) false→ℕ) (i : Block (k+3) false) (hi : flux k p<m i) :
    rowAt k p t m w=0 := by
  unfold rowAt measureB measureC measureA
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    coeffW_outside_cap k p w f hf m _ _ i hi,mul_zero,add_zero,sub_zero]

theorem all_initial_ell_iffAt (k p : ℕ) (hp : 0<p) (t : ℂ) (w : W k p)
    (f : FluxSpace (N k) (flux k p)) (hf : f.val=particleComplexEquiv (k+2) w.val) :
    (∀ v : Block (k+3) false→Fin (flux k p+1),
      ellLocalAt p (flux k p) t (spectatorExtractH (initialSplit k) v (physicalEquiv _ _ f))=0) ↔
    ∀ m : Block (k+3) false→ℕ,rowAt k p t m w=0 := by
  constructor
  · intro hv m
    by_cases h : ∀ i,m i≤flux k p
    · let v : Block (k+3) false→Fin (flux k p+1):=fun i=>⟨m i,by have hi:=h i; omega⟩
      have he:=hv v
      rw [ell_slice_eq_rowAt k p hp t w f hf] at he
      exact he
    · obtain ⟨i,hi⟩:=not_forall.mp h
      exact rowAt_outside_cap k p t w f hf m i (by omega)
  · intro hm v
    rw [ell_slice_eq_rowAt k p hp t w f hf v,hm]

theorem ellLocalAt_smul (p M : ℕ) (t : ℂ) (a : ℂ) (x : H 5 M) :
    ellLocalAt p M t (a•x)=a*ellLocalAt p M t x := by
  rw [← rawLocalRieszAt_inner,← rawLocalRieszAt_inner,inner_smul_right]

/-- Every actual globally correct-statistics state has the same
zero-test property for any frame, so one actual six-particle
direction works for every cluster in the Hamiltonian. -/
theorem all_ell_framesAt {N M p : ℕ} {J J' : Type*} [Fintype J] [Fintype J']
    (t : ℂ) (e : Fin (N+1)≃Fin 6⊕J) (e' : Fin (N+1)≃Fin 6⊕J')
    (f : FluxSpace N M)
    (hpar : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P N)^(p-1))*f.val) :
    (∀ v:J→Fin (M+1),ellLocalAt p M t (spectatorExtractH e v (physicalEquiv _ _ f))=0) →
    (∀ v:J'→Fin (M+1),ellLocalAt p M t (spectatorExtractH e' v (physicalEquiv _ _ f))=0) := by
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
  have hel:=congrArg (ellLocalAt p M t) hH'
  change ellLocalAt p M t (a•spectatorExtractH e' v (physicalEquiv N M f))=
      ellLocalAt p M t (spectatorExtractH e (v∘τ) (physicalEquiv N M f)) at hel
  rw [ellLocalAt_smul,h (v∘τ)] at hel
  exact (mul_eq_zero.mp hel).resolve_left ha

end FQHEResearch.JainJK02EllBindingAt
