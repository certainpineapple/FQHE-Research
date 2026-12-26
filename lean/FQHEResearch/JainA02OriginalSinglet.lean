import FQHEResearch.JainA02GlobalSinglet
import FQHEResearch.JainA02PhysicalH0

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02OriginalSinglet
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02GlobalRaise
open FQHEResearch.JainA02GlobalSinglet
open FQHEResearch.JainA02PhysicalSU2
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02DeltaRelativeMinimum
open FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainDifferencePrime
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainActualPartial
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02PhysicalH0

noncomputable def globalEuler {N : ℕ} (f : P N) : P N:=vectorField Finset.univ 1 f

private theorem globalEuler_one (N : ℕ) : globalEuler (1:P N)=0 := by
  rw [show (1:P N)=C (1:ℂ) from (map_one (C : ℂ→+*P N)).symm]
  exact vector_C (N:=N) Finset.univ 1 1

theorem Euler_mul {N : ℕ} (f g : P N) (a b : ℂ)
    (hf : globalEuler f=C a*f) (hg : globalEuler g=C b*g) :
    globalEuler (f*g)=C (a+b)*(f*g) := by
  unfold globalEuler at *
  rw [vector_mul,hf,hg,map_add]
  ring

theorem Euler_prod {N : ℕ} {I : Type*} (S : Finset I) (f : I→P N) (d : I→ℂ)
    (h : ∀ i∈S,globalEuler (f i)=C (d i)*f i) :
    globalEuler (∏ i∈S,f i)=C (∑ i∈S,d i)*(∏ i∈S,f i) := by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [globalEuler_one]
  | @insert i S hi ih=>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact Euler_mul _ _ _ _ (h i (Finset.mem_insert_self _ _)) (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))

theorem Euler_pow {N : ℕ} (f : P N) (a : ℂ) (h : globalEuler f=C a*f) (r : ℕ) :
    globalEuler (f^r)=C ((r:ℂ)*a)*f^r := by
  induction r with
  | zero=>simp [globalEuler_one]
  | succ r ih=>
    rw [pow_succ,Euler_mul _ _ _ _ ih h,Nat.cast_succ]
    congr 1
    ring

theorem Euler_Delta (N : ℕ) : globalEuler (Delta N)=C (((N+1).choose 2:ℕ):ℂ)*Delta N := by
  classical
  unfold Delta
  have h : ∀ e : Edge N,globalEuler (difference e.val.1 e.val.2)=C (1:ℂ)*difference e.val.1 e.val.2 := by
    intro e
    unfold globalEuler difference
    rw [vector_sub,vector_X _ _ _ (Finset.mem_univ _),vector_X _ _ _ (Finset.mem_univ _)]
    simp
  have he:=Euler_prod Finset.univ (fun e : Edge N=>difference e.val.1 e.val.2) (fun _=>1) (fun e _=>h e)
  have hc := internal_edge_card (Finset.univ : Finset (Fin (N+1)))
  simp at hc
  simpa [hc] using he

theorem choose_two_even (n : ℕ) : Nat.choose (2*n) 2=n*(2*n-1) := by
  rw [Nat.choose_two_right]
  have he : 2*n*(2*n-1)=2*(n*(2*n-1)):=by ring
  rw [he,Nat.mul_div_cancel_left _ (by decide : 0<2)]

private theorem euler_cancel_factor {R : Type*} [CommRing R] (d c b f g : R)
    (h : c*d*f+d*g=(c+b)*(d*f)) : d*g=d*(b*f) := by
  linear_combination h

theorem target_Euler (k p q : ℕ) (hp : 0<p) :
    globalEuler (particleComplexEquiv (k+2) (hatState k p q))=
      C (((k+3)*flux k p:ℕ):ℂ)*particleComplexEquiv (k+2) (hatState k p q) := by
  let n:=k+3
  let D : P (2*(k+2)+1) := Delta (2*(k+2)+1)
  let Q : P (2*(k+2)+1) := particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k (q+1)))
  have hn : 3≤n:=by dsimp [n]; omega
  have hc : (2*(k+2)+1+1).choose 2=n*(2*n-1):=by
    rw [show 2*(k+2)+1+1=2*(k+3) by omega,choose_two_even] <;> rfl
  have hD : globalEuler D=C ((n*(2*n-1):ℕ):ℂ)*D:=by
    unfold D
    rw [Euler_Delta,hc]
  have hF := actual_native_euler (k+2) (q+1) (physicalM n (q+1))
  change globalEuler (particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom
      (unshiftedProjectedPolynomial n (q+1) (physicalM n (q+1)))))=
      C ((n*((q+1)*(2*n-1)+n-2):ℕ):ℂ)*_ at hF
  rw [native_residual_transport] at hF
  change globalEuler (D^((q+1)-1)*Q)=C _*(D^((q+1)-1)*Q) at hF
  rw [Nat.add_sub_cancel,show globalEuler (D^q*Q)=globalEuler (D^q)*Q+D^q*globalEuler Q from vector_mul _ _ _ _,
    Euler_pow _ _ hD] at hF
  letI : NoZeroDivisors (P (2*(k+2)+1)):=FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  have hQ : globalEuler Q=C ((n*(3*n-3):ℕ):ℂ)*Q := by
    apply mul_left_cancel₀ (pow_ne_zero q (Delta_ne (2*(k+2)+1)))
    have hN : n*((q+1)*(2*n-1)+n-2)=q*(n*(2*n-1))+n*(3*n-3):=by
      have h1 : (q+1)*(2*n-1)+n-2=q*(2*n-1)+(3*n-3):=by
        rw [Nat.add_mul,one_mul]
        omega
      rw [h1]
      ring
    have hcoeff : ((n*((q+1)*(2*n-1)+n-2):ℕ):ℂ)=(q:ℂ)*((n*(2*n-1):ℕ):ℂ)+((n*(3*n-3):ℕ):ℂ) := by exact_mod_cast hN
    rw [hcoeff,map_add] at hF
    exact euler_cancel_factor (D^q) (C ((q:ℂ)*((n*(2*n-1):ℕ):ℂ))) (C ((n*(3*n-3):ℕ):ℂ)) Q (globalEuler Q) hF
  unfold hatState
  simp only [map_smul,map_mul,map_pow,actual_Delta_transport]
  let a : ℂ := (((JainLocalTransfer.parameter ((q+1:ℕ):ℝ))^2 /
    JainCalibrationActual.rootCoeff (k+1) p ((JainOrderedParticle.orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)):ℝ):ℂ)
  change globalEuler (a • (D^(p-1)*Q))=C (((k+3)*flux k p:ℕ):ℂ)*(a • (D^(p-1)*Q))
  simp only [Algebra.smul_def]
  change globalEuler (C a*(D^(p-1)*Q))=C (((k+3)*flux k p:ℕ):ℂ)*(C a*(D^(p-1)*Q))
  rw [show globalEuler (C _*(D^(p-1)*Q))=C _*globalEuler (D^(p-1)*Q) from vector_C_mul _ _ _ _,
    Euler_mul _ _ _ _ (Euler_pow _ _ hD _) hQ]
  have hN : n*(flux k p)=(p-1)*(n*(2*n-1))+n*(3*n-3):=by
    unfold flux
    have he : p*(2*n-1)+n-2=(p-1)*(2*n-1)+3*n-3:=by
      have hh : p=p-1+1:=by omega
      nth_rewrite 1 [hh]
      rw [Nat.add_mul,one_mul]
      omega
    change n*(p*(2*n-1)+n-2)=_
    rw [he,show (p-1)*(2*n-1)+3*n-3=(p-1)*(2*n-1)+(3*n-3) by omega]
    ring
  have hcoeff : ((n*flux k p:ℕ):ℂ)=((p-1:ℕ):ℂ)*((n*(2*n-1):ℕ):ℂ)+((n*(3*n-3):ℕ):ℂ) := by exact_mod_cast hN
  rw [show (k+3)*flux k p=n*flux k p from rfl,hcoeff]
  exact mul_left_comm _ _ _

theorem all_W_Euler (k p : ℕ) (hp : 0<p) (f : JainActualPartial.CPoly (k+3)) (hf : f∈W k p) :
    globalEuler (particleComplexEquiv (k+2) f)=
      C (((k+3)*flux k p:ℕ):ℂ)*particleComplexEquiv (k+2) f := by
  induction hf using Submodule.span_induction with
  | mem f hf=>obtain ⟨q,rfl⟩:=hf; exact target_Euler k p q hp
  | zero=>rw [map_zero]; simp [globalEuler,vector_zero]
  | add f g hf hg hF hG=>
    rw [map_add,show globalEuler (_+_)=globalEuler _+globalEuler _ from vector_add _ _ _ _,hF,hG]
    exact (mul_add _ _ _).symm
  | smul r f hf hF=>
    rw [map_smul]
    simp only [Algebra.smul_def]
    change globalEuler (C r*particleComplexEquiv (k+2) f) =_
    rw [show globalEuler (C r*_)=C r*globalEuler _ from vector_C_mul _ _ _ _,hF]
    change C r*(C (((k+3)*flux k p:ℕ):ℂ)*particleComplexEquiv (k+2) f)=
      C (((k+3)*flux k p:ℕ):ℂ)*(C r*particleComplexEquiv (k+2) f)
    exact mul_left_comm _ _ _

/-- All original physical H0 zero modes are total angular
momentum zero: actual global raising and Euler weight zero,
then physical adjoint forces global lowering zero. -/
theorem original_zero_modes_singlet (k p : ℕ) (hp : 0<p) (g : ℕ→ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (f : FluxSpace (N k) (flux k p))
    (hpar : ∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val)
    (hzero : H0 p g (physicalEquiv _ _ f)=0) :
    raiseFlux Finset.univ f=0 ∧ zFlux Finset.univ f=0 ∧ lowerFlux Finset.univ f=0 := by
  have hf:=((original_Eq13 k p hp g hg).2 f).mpr ⟨hpar,hzero⟩
  have hR : raiseFlux Finset.univ f=0:=by
    apply Subtype.ext
    have he:=all_W_raise_zero k p _ hf
    rw [AlgEquiv.apply_symm_apply] at he
    exact he
  have hZ : zFlux Finset.univ f=0:=by
    apply Subtype.ext
    have h:=all_W_Euler k p hp ((particleComplexEquiv (k+2)).symm f.val) hf
    rw [AlgEquiv.apply_symm_apply] at h
    change clusterTwiceZ (flux k p) Finset.univ f.val=0
    unfold clusterTwiceZ
    rw [show vectorField Finset.univ 1 f.val=globalEuler f.val from rfl,h]
    simp only [Finset.card_univ,Fintype.card_fin,count_eq]
    have hcoeff : ((2*(k+3)*flux k p:ℕ):ℂ)=(2:ℂ)*(((k+3)*flux k p:ℕ):ℂ) := by
      exact_mod_cast Nat.mul_assoc 2 (k+3) (flux k p)
    rw [hcoeff,map_mul,mul_assoc]
    exact sub_self ((C (2:ℂ):P (N k))*(C (((k+3)*flux k p:ℕ):ℂ)*f.val))
  refine ⟨hR,hZ,?_⟩
  let x:=physicalEquiv (N k) (flux k p) f
  let L:=transport (lowerFlux (N:=N k) (M:=flux k p) Finset.univ)
  let R:=transport (raiseFlux (N:=N k) (M:=flux k p) Finset.univ)
  have hRx : R x=0:=by unfold R x; rw [transport_apply,hR,map_zero]
  have hRL : R (L x)=0:=by
    have he:=(transport_lie _ _ _ (actual_flux_lie (M:=flux k p) (N:=N k) Finset.univ)).RL x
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
  apply (physicalEquiv (N k) (flux k p)).injective
  rw [map_zero]
  simpa [L,x,transport_apply] using hz

end FQHEResearch.JainA02OriginalSinglet
