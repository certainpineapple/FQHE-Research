import FQHEResearch.JainA02TargetClusterOrder
import FQHEResearch.JainActualPermutationParity

open scoped BigOperators
open Equiv Perm
namespace FQHEResearch.JainA02TargetStatistics
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainUnshiftedProjected
open FQHEResearch.JainSlaterFactor
open FQHEResearch.JainActualPermutationParity
open FQHEResearch.JainActualPartial
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainElectronicGlobalChain

theorem relabel_sign_general {n : ℕ} (τ σ : Equiv.Perm (Part n)) :
    ((sign (permRelabel τ σ):ℤ):ℝ)=((sign τ:ℤ):ℝ)*((sign σ:ℤ):ℝ) := by
  unfold permRelabel
  change ((sign (τ.symm.trans σ):ℤ):ℝ)=_
  rw [sign_trans,sign_symm]
  simp [mul_comm]

theorem relabel_vander_general {n q : ℕ} (τ : Equiv.Perm (Part n)) (π : Fin q→Equiv.Perm (Part n)) :
    vandermondeSign (familyRelabel τ π)=(((sign τ:ℤ):ℝ)^q)*vandermondeSign π := by
  unfold vandermondeSign
  change (∏ f,((sign (permRelabel τ (π f)):ℤ):ℝ))=_
  simp_rw [relabel_sign_general]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem relabel_weight_general {n q : ℕ} (M : ℝ) (τ : Equiv.Perm (Part n))
    (π : Fin q→Equiv.Perm (Part n)) (σ : Equiv.Perm (Part n)) :
    termWeight M (familyRelabel τ π) (permRelabel τ σ)=
      (((sign τ:ℤ):ℝ)^(q+1))*termWeight M π σ := by
  unfold termWeight
  rw [relabel_vander_general,relabel_physical_prod]
  simp only [Units.smul_def,zsmul_eq_mul]
  rw [relabel_sign_general,pow_succ]
  ring

/-- The literal native polynomial has correct full
permutation statistics, directly reindexing all terms,
not just checking selected transpositions. -/
theorem native_parity_all (n q : ℕ) (M : ℝ) (τ : Equiv.Perm (Part n)) :
    MvPolynomial.rename τ (unshiftedProjectedPolynomial n q M)=
      MvPolynomial.C ((((sign τ:ℤ):ℝ))^(q+1))*unshiftedProjectedPolynomial n q M := by
  classical
  unfold unshiftedProjectedPolynomial
  simp only [map_sum,MvPolynomial.rename_monomial,Finset.mul_sum]
  rw [← (familyRelabel (q:=q) τ.symm).sum_comp]
  apply Finset.sum_congr rfl
  intro π _
  rw [← (permRelabel τ.symm).sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  rw [relabel_monomial_exponents,relabel_weight_general]
  have hπ : familyRelabel τ (familyRelabel τ.symm π)=π := by
    funext f
    apply Equiv.ext
    intro i
    simp [familyRelabel,permRelabel]
  have hσ : permRelabel τ (permRelabel τ.symm σ)=σ:=by
    apply Equiv.ext
    intro i
    simp [permRelabel]
  rw [hπ,hσ,sign_symm,MvPolynomial.C_mul_monomial]

theorem native_parity_transport (t q : ℕ) (hq : 0<q) (M : ℝ) (σ : Equiv.Perm (Fin (2*t+1+1))) :
    MvPolynomial.rename σ (particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom
      (unshiftedProjectedPolynomial (t+1) q M)))=
      (((sign σ:ℤ):P (2*t+1))^(q-1))*
        particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom (unshiftedProjectedPolynomial (t+1) q M)) := by
  let e:=particleEquiv (t+1)
  let τ : Equiv.Perm (JainActualPermutationParity.Part (t+1)):=e.trans (σ.trans e.symm)
  have he : σ∘e=e∘τ:=by
    funext i
    change σ (e i)=e (e.symm (σ (e i)))
    exact (e.apply_symm_apply _).symm
  have hs : sign τ=sign σ:=by
    unfold τ
    rw [← Equiv.trans_assoc]
    exact sign_symm_trans_trans _ _
  have h:=native_parity_all (t+1) q M τ
  have hmap:=congrArg (fun f=>particleComplexEquiv t (MvPolynomial.map Complex.ofRealHom f)) h
  have hpow : ((sign σ:ℤ):P (2*t+1))^(q+1)=((sign σ:ℤ):P (2*t+1))^(q-1):=by
    have hh : ((sign σ:ℤ):P (2*t+1))^2=1:=by
      have h:=Int.units_eq_one_or (sign σ)
      rcases h with h|h <;> simp [h]
    rw [show q+1=q-1+2 by omega,pow_add,hh,mul_one]
  rw [← hpow]
  simp only [particleComplexEquiv,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_rename] at hmap ⊢
  let F : MvPolynomial (Fin (t+1)×Bool) ℝ := unshiftedProjectedPolynomial (t+1) q M
  have hrel : MvPolynomial.rename (σ∘e) (MvPolynomial.map Complex.ofRealHom F)=
      MvPolynomial.rename (e∘τ) (MvPolynomial.map Complex.ofRealHom F) :=
    congrArg (fun g : (Fin (t+1)×Bool)→Fin (2*(t+1)) =>
      MvPolynomial.rename g (MvPolynomial.map Complex.ofRealHom F)) he
  refine hrel.trans ?_
  simp only [MvPolynomial.map_rename,MvPolynomial.rename_rename] at hmap
  simpa [F,e,hs,map_mul,map_pow,MvPolynomial.rename_C,MvPolynomial.map_C] using hmap

/-- Physical native residual is symmetric under all particle
permutations; parity q−1 is entirely supplied by actual Δ. -/
theorem native_residual_symmetric (k q : ℕ) (hq : 0<q)
    (σ : Equiv.Perm (Fin (2*(k+2)+1+1))) :
    MvPolynomial.rename σ (particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k q)))=
      particleComplexEquiv (k+2) (MvPolynomial.map Complex.ofRealHom (nativeResidual k q)) := by
  apply quotient_symmetric _ q _ _ (native_residual_transport k q)
  intro τ
  exact native_parity_transport (k+2) q hq _ τ

theorem hatState_parity (k p q : ℕ) (σ : Equiv.Perm (Fin (2*(k+2)+1+1))) :
    MvPolynomial.rename σ (particleComplexEquiv (k+2) (hatState k p q))=
      (((sign σ:ℤ):P (2*(k+2)+1))^(p-1))*particleComplexEquiv (k+2) (hatState k p q) := by
  unfold hatState
  simp only [map_smul,map_mul,map_pow,actual_Delta_transport]
  rw [Delta_rename,native_residual_symmetric k (q+1) (by omega),mul_pow,mul_smul_comm]
  simp only [mul_assoc]

end FQHEResearch.JainA02TargetStatistics
