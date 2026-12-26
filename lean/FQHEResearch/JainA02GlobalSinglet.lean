import FQHEResearch.JainA02TargetFlux
import FQHEResearch.JainA02SingletRelative
import FQHEResearch.JainA02OriginalEq13

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02GlobalSinglet
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02GlobalRaise
open FQHEResearch.JainA02SingletRelative
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02ActualSingletRows
open FQHEResearch.JainA02PhysicalSU2
open FQHEResearch.JainA02NativeClusterOrder
open FQHEResearch.JainActualPartial
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainElectronicGlobalChain
open FQHEResearch.JainA02OriginalEq13

theorem sum_rowLabels (n : ℕ) : (∑ r : Fin n×Bool,(rowLabel r).val)=n*n := by
  rw [Fintype.sum_prod_type]
  have hb (j : Fin n) : (∑ b : Bool,(rowLabel (j,b)).val)=2*j.val+1:=by simp [Fintype.sum_bool,rowLabel] <;> omega
  simp_rw [hb]
  clear hb
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ]
    have he : (∑ i : Fin n,(2*(i.val+1)+1))=(∑ i : Fin n,(2*i.val+1))+2*n:=by
      simp_rw [show ∀ i : Fin n,2*(i.val+1)+1=(2*i.val+1)+2 from fun _=>by omega]
      simp [Finset.sum_add_distrib,Nat.mul_comm]
    rw [he,ih]
    ring

theorem sum_exponentLabels (n : ℕ) : (∑ r : Fin n×Bool,exponentLabel r)=n*(2*n-1) := by
  rw [Fintype.sum_prod_type]
  have hb (j : Fin n) : (∑ b : Bool,exponentLabel (j,b))=4*j.val+1:=by simp [Fintype.sum_bool,exponentLabel]; omega
  simp_rw [hb]
  clear hb
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ]
    have he : (∑ i : Fin n,(4*(i.val+1)+1))=(∑ i : Fin n,(4*i.val+1))+4*n:=by
      simp_rw [show ∀ i : Fin n,4*(i.val+1)+1=(4*i.val+1)+4 from fun _=>by omega]
      simp [Finset.sum_add_distrib,Nat.mul_comm]
    rw [he,ih]
    cases n with
    | zero=>decide
    | succ n=>
      change 4*0+1+((n+1)*(2*(n+1)-1)+4*(n+1))=(n+1+1)*(2*(n+1+1)-1)
      have h : 2*(n+1)-1=2*n+1:=by omega
      have h' : 2*(n+1+1)-1=2*n+3:=by omega
      rw [h,h']
      ring

theorem native_output_total {n q : ℕ} (M : ℝ) (π : Fin q→Equiv.Perm (Fin n×Bool))
    (σ : Equiv.Perm (Fin n×Bool)) (hw : termWeight M π σ≠0) :
    (∑ i,unshiftedOutput π σ i)=n*(q*(2*n-1)+n-2) := by
  have h (i : Fin n×Bool) : shiftedOutput π σ i=unshiftedOutput π σ i+1:=by
    have hne : shiftedOutput π σ i≠0:=fun h=>hw (termWeight_zero_of_shifted_zero M π σ i h)
    unfold unshiftedOutput
    omega
  have he : (∑ i,shiftedOutput π σ i)=q*(n*(2*n-1))+n*n := by
    unfold shiftedOutput inputExponent
    rw [Finset.sum_add_distrib,Finset.sum_comm]
    have hr : (∑ i : Fin n×Bool,(rowLabel (σ i)).val)=(∑ i : Fin n×Bool,(rowLabel i).val) :=
      Equiv.sum_comp σ (fun i=> (rowLabel i).val)
    rw [hr,sum_rowLabels]
    have he' (f : Fin q) : (∑ i : Fin n×Bool,exponentLabel (π f i))=n*(2*n-1) :=
      (Equiv.sum_comp (π f) (fun i=>exponentLabel i)).trans (sum_exponentLabels n)
    simp_rw [he']
    simp [Nat.mul_comm]
  simp_rw [h,Finset.sum_add_distrib] at he
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,mul_one] at he
  change (∑ i,unshiftedOutput π σ i)+n*2=q*(n*(2*n-1))+n*n at he
  by_cases hn : n=0
  · subst n; simp
  by_cases h1 : n=1
  · subst n
    simp at he ⊢
    omega
  have hgeom : n*(q*(2*n-1)+n-2)+n*2=q*(n*(2*n-1))+n*n:=by
    have hge : 2≤q*(2*n-1)+n:=by omega
    calc
      _=n*((q*(2*n-1)+n-2)+2):=by ring
      _=n*(q*(2*n-1)+n):=by rw [Nat.sub_add_cancel hge]
      _=_:=by ring
  omega

theorem actual_native_euler (t q : ℕ) (M : ℝ) :
    let F:=particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial (t+1) q M))
    vectorField Finset.univ 1 F=C (((t+1)*(q*(2*(t+1)-1)+(t+1)-2):ℕ):ℂ)*F := by
  classical
  dsimp only
  unfold unshiftedProjectedPolynomial
  simp only [map_sum,vector_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hw : termWeight M π σ=0
  · simp [hw,vector_zero]
  · unfold particleComplexEquiv
    rw [MvPolynomial.map_monomial,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_monomial,vector_euler_monomial]
    congr 2
    unfold subsetDegree
    have hd : (∑ i : Fin (2*t+1+1),
        (Finsupp.mapDomain (particleEquiv (t+1)) (exponentVector (unshiftedOutput π σ))) i)=
          ∑ j : Fin (t+1)×Bool,unshiftedOutput π σ j := by
      let e := particleEquiv (t+1)
      let d := exponentVector (unshiftedOutput π σ)
      have hc : (∑ j : Fin (t+1)×Bool, (Finsupp.mapDomain e d) (e j))=
          (∑ i : Fin (2*(t+1)), (Finsupp.mapDomain e d) i) :=
        Equiv.sum_comp e (fun i : Fin (2*(t+1))=>(Finsupp.mapDomain e d) i)
      refine hc.symm.trans ?_
      apply Finset.sum_congr rfl
      intro j _
      exact (Finsupp.mapDomain_apply e.injective d j).trans (by rfl)
    exact_mod_cast hd.trans (native_output_total M π σ hw)

theorem globalRaise_Delta (t : ℕ) : globalRaise (Delta (2*t+1))=0 := by
  rw [← actual_Delta_transport]
  have h : MvPolynomial.map Complex.ofRealHom (orderedVandermonde (t+1))=
      FQHEResearch.JainVandermondeExpansion.orderedVanderR (R:=ℂ) (t+1) := by
    unfold orderedVandermonde FQHEResearch.JainVandermondeExpansion.orderedVanderR
    simp only [map_prod,map_sub,MvPolynomial.map_X]
  rw [h]
  exact actual_vandermonde_singlet t

set_option maxHeartbeats 600000 in
theorem target_raising_zero (k p q : ℕ) :
    globalRaise (particleComplexEquiv (k+2) (hatState k p q))=0 := by
  let Q:=particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k (q+1)))
  have h:=actual_unshifted_raising_zero (k+2) (q+1) (physicalM (k+3) (q+1))
  rw [native_residual_transport,globalRaise_mul,globalRaise_pow_zero _ (globalRaise_Delta (k+2)),
    zero_mul,zero_add] at h
  letI : NoZeroDivisors (P (N k)) := FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  have hQ : globalRaise Q=0:=(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (Delta_ne _))
  unfold hatState
  simp only [map_smul,map_mul,map_pow,actual_Delta_transport]
  let a : ℂ := (((JainLocalTransfer.parameter ((q+1:ℕ):ℝ))^2 /
    JainCalibrationActual.rootCoeff (k+1) p ((orderedVandermonde (k+3))^(p-1)*nativeResidual k (q+1)):ℝ):ℂ)
  change globalRaise (a • (Delta (2*(k+2)+1)^(p-1)*Q))=0
  rw [Algebra.smul_def]
  change globalRaise (C a*(Delta (2*(k+2)+1)^(p-1)*Q))=0
  rw [globalRaise_C_mul,globalRaise_mul,globalRaise_pow_zero _ (globalRaise_Delta (k+2)),hQ,zero_mul,mul_zero,add_zero,mul_zero]

/-- All actual zero modes are globally highest under the
physical L_+, by Eq13 and the literal raising-invariant
actual Jain family. This also preserves six-body exclusion. -/
theorem all_W_raise_zero (k p : ℕ) (f : JainActualPartial.CPoly (k+3)) (hf : f∈W k p) :
    globalRaise (particleComplexEquiv (k+2) f)=0 := by
  induction hf using Submodule.span_induction with
  | mem f hf=>obtain ⟨q,rfl⟩:=hf; exact target_raising_zero k p q
  | zero=>rw [map_zero]; exact vector_zero (N:=2*(k+2)+1) Finset.univ 0
  | add f g hf hg hF hG=>rw [map_add,globalRaise_add,hF,hG,add_zero]
  | smul r f hf hF=>
    rw [map_smul,Algebra.smul_def]
    change globalRaise (C r*particleComplexEquiv (k+2) f)=0
    rw [globalRaise_C_mul,hF,mul_zero]

end FQHEResearch.JainA02GlobalSinglet
