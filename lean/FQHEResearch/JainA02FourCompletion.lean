import FQHEResearch.JainA02FourBoundary

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02FourCompletion
open FQHEResearch.JainA02FourBoundary
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02GlobalRaise
open FQHEResearch.JainA02OriginalSinglet
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02PhysicalSU2

noncomputable def scalarFour (p : ℕ) : ℂ→ₗ[ℂ]P 3 where
  toFun c:=c • nativeFour p
  map_add' a b:=add_smul a b _
  map_smul' a b:=by simp only [RingHom.id_apply,smul_eq_mul,mul_smul]

theorem scalarFour_inj (p : ℕ) (hp : 0<p) : Function.Injective (scalarFour p) := by
  intro a b hab
  change a • nativeFour p=b • nativeFour p at hab
  simp only [Algebra.smul_def] at hab
  letI : NoZeroDivisors (P 3):=FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  have h : (C a:P 3)=C b := mul_right_cancel₀ (nativeFour_ne p hp) hab
  exact (MvPolynomial.C_injective (Fin 4) ℂ) h

theorem four_eq_line (p : ℕ) (hp : 0<p) :
    LinearMap.range (scalarFour p)=Z4 p ∧ Module.finrank ℂ (Z4 p)=1 := by
  classical
  let J : Z4 p→ₗ[ℂ]FluxSpace 3 (p*3):=(Z4 p).subtype.codRestrict _
    (fun f=>f.prop.fluxDegree)
  have hJ : Function.Injective J:=fun a b h=>Subtype.ext
    (congrArg (fun f : FluxSpace 3 (p*3)=>f.val) h)
  let I:=(fluxCoeffEquiv 3 (p*3)).toLinearMap.comp J
  letI : FiniteDimensional ℂ (Z4 p):=FiniteDimensional.of_injective I
    ((fluxCoeffEquiv _ _).injective.comp hJ)
  let E:=LinearEquiv.ofInjective (scalarFour p) (scalarFour_inj p hp)
  letI : FiniteDimensional ℂ (LinearMap.range (scalarFour p)) :=
    FiniteDimensional.of_injective E.symm.toLinearMap E.symm.injective
  have hle : LinearMap.range (scalarFour p)≤Z4 p := by
    intro f hf
    obtain ⟨c,rfl⟩:=hf
    exact (Z4 p).smul_mem c (nativeFour_mem p hp)
  have hr : Module.finrank ℂ (LinearMap.range (scalarFour p))=1 := by
    rw [← E.finrank_eq,Module.finrank_self]
  have he := Submodule.eq_of_le_of_finrank_le hle
    (by rw [hr]; exact four_upper p hp)
  exact ⟨he,he ▸ hr⟩

/-- Exact p-native target is the sole physical zero-mode line
in the sector; H0 has no six-body term at four particles. -/
theorem four_physical_unique (p : ℕ) (hp : 0<p) (g : ℕ→ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (f : FluxSpace 3 (p*3)) :
    ((∀ σ : Equiv.Perm (Fin 4),MvPolynomial.rename σ f.val=
        (((Equiv.Perm.sign σ:ℤ):P 3)^(p-1))*f.val) ∧
      H0 p g (physicalEquiv _ _ f)=0) ↔
    ∃ c : ℂ,c • nativeFour p=f.val := by
  rw [← physical_four_iff p g hg f,← (four_eq_line p hp).1]
  rfl

/-- The unique physical state and every multiple are actual angular
singlets, by native raising, Euler and physical adjoint. -/
theorem four_physical_singlet (p : ℕ) (hp : 0<p) (g : ℕ→ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (f : FluxSpace 3 (p*3))
    (hpar : ∀ σ : Equiv.Perm (Fin 4),MvPolynomial.rename σ f.val=
        (((Equiv.Perm.sign σ:ℤ):P 3)^(p-1))*f.val)
    (hzero : H0 p g (physicalEquiv _ _ f)=0) :
    raiseFlux Finset.univ f=0 ∧ zFlux Finset.univ f=0 ∧ lowerFlux Finset.univ f=0 := by
  obtain ⟨c,hc⟩ := (four_physical_unique p hp g hg f).mp ⟨hpar,hzero⟩
  have hc' : f.val=C c*nativeFour p:=by
    rw [← hc,Algebra.smul_def]
    rfl
  have hR : raiseFlux Finset.univ f=0 := by
    apply Subtype.ext
    change globalRaise f.val=0
    rw [hc',globalRaise_C_mul,nativeFour_raise,mul_zero]
  have heuler : globalEuler f.val=C (((2*(p*3):ℕ):ℂ))*f.val := by
    rw [hc']
    change globalEuler (C c*nativeFour p)=_
    rw [show globalEuler (C c*nativeFour p)=C c*globalEuler (nativeFour p) from
      vector_C_mul _ _ _ _,nativeFour_euler]
    exact mul_left_comm _ _ _
  have hZ : zFlux Finset.univ f=0:=by
    apply Subtype.ext
    change clusterTwiceZ (p*3) Finset.univ f.val=0
    unfold clusterTwiceZ
    rw [show vectorField Finset.univ 1 f.val=globalEuler f.val from rfl,heuler]
    simp only [Finset.card_univ,Fintype.card_fin]
    have hcoeff : (((4*(p*3)):ℕ):ℂ)=(2:ℂ)*(((2*(p*3)):ℕ):ℂ) := by
      exact_mod_cast (Nat.mul_assoc 2 2 (p*3))
    rw [hcoeff,map_mul,mul_assoc]
    exact sub_self ((C (2:ℂ):P 3)*(C (((2*(p*3)):ℕ):ℂ)*f.val))
  refine ⟨hR,hZ,?_⟩
  let x:=physicalEquiv 3 (p*3) f
  let L:=transport (lowerFlux (N:=3) (M:=p*3) Finset.univ)
  let R:=transport (raiseFlux (N:=3) (M:=p*3) Finset.univ)
  have hRx : R x=0:=by unfold R x; rw [transport_apply,hR,map_zero]
  have hRL : R (L x)=0:=by
    have he:=(transport_lie _ _ _ (actual_flux_lie (M:=p*3) (N:=3) Finset.univ)).RL x
    change R (L x)-L (R x)=_ at he
    rw [hRx,map_zero,sub_zero] at he
    rw [he]
    unfold x
    rw [transport_apply,hZ,map_zero]
  have hh : @inner ℂ _ _ (L x) (L x)=0:=by
    rw [← transport_raise_adjoint Finset.univ x (L x)]
    change @inner ℂ _ _ x (R (L x))=0
    rw [hRL,inner_zero_right]
  have hz : L x=0:=inner_self_eq_zero.mp hh
  apply (physicalEquiv 3 (p*3)).injective
  rw [map_zero]
  simpa [L,x,transport_apply] using hz

end FQHEResearch.JainA02FourCompletion
