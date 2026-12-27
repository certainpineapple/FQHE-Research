import FQHEResearch.JainA06Ladders
import FQHEResearch.JainA08Occupation

open Equiv.Perm
namespace FQHEResearch.JainA06
open JainA02PhysicalAdjoint JainA01PhysicalPermutations JainA02RelativeIdeal JainA02FluxBasis JainA08Occupation

def liftPerm {N k : ℕ} {J : Type*} (e : Fin (N+1)≃Fin (k+1)⊕J)
    (σ : Equiv.Perm (Fin (k+1))) : Equiv.Perm (Fin (N+1)) :=
  e.trans ((Equiv.sumCongr σ (Equiv.refl J)).trans e.symm)

theorem liftPerm_sign {N k : ℕ} {J : Type*} [Fintype J] (e : Fin (N+1)≃Fin (k+1)⊕J)
    (σ : Equiv.Perm (Fin (k+1))) : sign (liftPerm e σ)=sign σ := by
  classical
  unfold liftPerm
  rw [← Equiv.trans_assoc]
  change sign ((e.symm.symm.trans (Equiv.sumCongr σ (Equiv.refl J))).trans e.symm)=_
  rw [sign_symm_trans_trans,sign_sumCongr]
  simp

theorem cfgPull_merge {N M k : ℕ} {J : Type*} (e : Fin (N+1)≃Fin (k+1)⊕J)
    (σ : Equiv.Perm (Fin (k+1))) (u : Config k M) (v : J→Fin (M+1)) :
    cfgPull (liftPerm e σ) (mergeCfg e u v)=mergeCfg e (cfgPull σ u) v := by
  funext i
  cases h:e i <;> simp [cfgPull,liftPerm,mergeCfg,h]

theorem extract_perm {N M k : ℕ} {J : Type*} [Fintype J] (e : Fin (N+1)≃Fin (k+1)⊕J)
    (σ : Equiv.Perm (Fin (k+1))) (v : J→Fin (M+1)) (f : FluxSpace N M) :
    slice e v (permFlux (liftPerm e σ) f)=permFlux σ (slice e v f) := by
  apply coeffVector_injective
  funext u
  rw [slice_coeff,permFlux_coeff,cfgPull_merge,permFlux_coeff,slice_coeff]

/-- Every actual spectator extraction of a global fermion/boson
state lies in the genuine local exchange sector. -/
theorem slice_parity {N M p k : ℕ} {J : Type*} [Fintype J]
    (e : Fin (N+1)≃Fin (k+1)⊕J) (v : J→Fin (M+1)) (f : FluxSpace N M)
    (hpar : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ f.val=
      (((sign σ:ℤ):P N)^(p-1))*f.val) :
    ∀ σ : Equiv.Perm (Fin (k+1)),
      permFlux σ (slice e v f)=(((sign σ:ℤ):ℂ)^(p-1))•slice e v f := by
  intro σ
  rw [← extract_perm e σ v f,permFlux_of_parity f hpar,liftPerm_sign,map_smul]


theorem slice_stats {N M p k : ℕ} {J : Type*} [Fintype J]
    (e : Fin (N+1)≃Fin (k+1)⊕J) (v : J→Fin (M+1)) {f : FluxSpace N M}
    (hpar : Statistics p f.val) : Statistics p (slice e v f).val := by
  intro σ
  rw [← permFlux_val,slice_parity e v f hpar]
  change _ • (slice e v f).val = _
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_pow,map_intCast]

end FQHEResearch.JainA06
