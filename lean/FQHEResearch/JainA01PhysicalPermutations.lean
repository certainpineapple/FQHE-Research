import FQHEResearch.JainA01SpectatorLadders

open MvPolynomial Equiv Equiv.Perm
open scoped BigOperators
namespace FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainA01SpectatorTensor
open FQHEResearch.JainA01SpectatorLadders
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxHilbert
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02TargetStatistics

def cfgPull {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (a : Config N M) : Config N M :=
  fun i=>a (σ i)

def cfgPullEquiv {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) : Config N M≃Config N M where
  toFun := cfgPull σ
  invFun := cfgPull σ.symm
  left_inv a:=by funext i; simp [cfgPull]
  right_inv a:=by funext i; simp [cfgPull]

/-- Relabel the actual bounded polynomial coefficient basis. -/
noncomputable def permFlux {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) :
    FluxSpace N M→ₗ[ℂ]FluxSpace N M where
  toFun f:=vectorPoly (fun a=>coeffVector f (cfgPull σ a))
  map_add' f g:=by
    apply coeffVector_injective
    funext a
    simp only [coeff_vectorPoly,map_add,Pi.add_apply]
  map_smul' c f:=by
    apply coeffVector_injective
    funext a
    simp only [coeff_vectorPoly,map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]

theorem permFlux_coeff {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (f : FluxSpace N M) (a : Config N M) :
    coeffVector (permFlux σ f) a=coeffVector f (cfgPull σ a) := by
  change coeffVector (vectorPoly _) a=_
  rw [coeff_vectorPoly]

theorem rename_cfgMonomial {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (a : Config N M) :
    MvPolynomial.rename σ (configMonomial a)=configMonomial (cfgPull σ.symm a) := by
  unfold configMonomial
  rw [MvPolynomial.rename_monomial]
  have he : Finsupp.mapDomain σ (configExponent a)=configExponent (cfgPull σ.symm a) := by
    ext j
    obtain ⟨i,rfl⟩:=σ.surjective j
    rw [Finsupp.mapDomain_apply σ.injective]
    change (a i).val=(a (σ.symm (σ i))).val
    rw [Equiv.symm_apply_apply]
  rw [he]

/-- The coefficient action is exactly the original ordinary
polynomial permutation, not an unrelated Fock label action. -/
theorem permFlux_val {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (f : FluxSpace N M) :
    (permFlux σ f).val=MvPolynomial.rename σ f.val := by
  conv_lhs=>rw [flux_reconstruct (permFlux σ f)]
  conv_rhs=>rw [flux_reconstruct f]
  simp only [permFlux_coeff,map_sum,map_smul,rename_cfgMonomial]
  calc
    (∑ a:Config N M,coeffVector f (cfgPull σ a)•configMonomial a) =
      ∑ a:Config N M,coeffVector f (cfgPull σ (cfgPull σ.symm a))•
        configMonomial (cfgPull σ.symm a) :=
      (Equiv.sum_comp (cfgPullEquiv σ.symm) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [show cfgPull σ (cfgPull σ.symm a)=a from (cfgPullEquiv σ).apply_symm_apply a]

theorem cfgWeight_pull {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (a : Config N M) :
    configWeight N M (cfgPull σ a)=configWeight N M a := by
  unfold configWeight cfgPull
  exact Equiv.prod_comp σ (fun i=>orbitalWeight M (a i))

theorem permFlux_inner {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (f g : FluxSpace N M) :
    weightedInner (permFlux σ f) (permFlux σ g)=weightedInner f g := by
  unfold weightedInner
  simp only [permFlux_coeff]
  calc
    _ = ∑ a:Config N M,star (coeffVector f (cfgPull σ a))*configWeight N M (cfgPull σ a)*
      coeffVector g (cfgPull σ a) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [cfgWeight_pull]
    _ = _ := Equiv.sum_comp (cfgPullEquiv σ)
      (fun a : Config N M => star (coeffVector f a)*configWeight N M a*coeffVector g a)

theorem permFlux_inverse {N M : ℕ} (σ : Equiv.Perm (Fin (N+1))) (f : FluxSpace N M) :
    permFlux σ.symm (permFlux σ f)=f := by
  apply coeffVector_injective
  funext a
  simp only [permFlux_coeff]
  rw [show cfgPull σ (cfgPull σ.symm a)=a from (cfgPullEquiv σ).apply_symm_apply a]

/-- Statistics phase of the actual electronic state, now a
complex scalar on its honest flux-space vector. -/
theorem permFlux_of_parity {N M p : ℕ} (f : FluxSpace N M)
    (hpar : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ f.val=
      (((sign σ:ℤ):P N)^(p-1))*f.val) (σ : Equiv.Perm (Fin (N+1))) :
    permFlux σ f=(((sign σ:ℤ):ℂ)^(p-1))•f := by
  apply Subtype.ext
  rw [permFlux_val,hpar]
  change _=(((sign σ:ℤ):ℂ)^(p-1))•f.val
  rw [Algebra.smul_def]
  change _=MvPolynomial.C ((((sign σ:ℤ):ℂ)^(p-1)))*f.val
  rw [map_pow,map_intCast]

def liftPerm {N : ℕ} {J : Type*} (e : Fin (N+1)≃Fin 6⊕J)
    (σ : Equiv.Perm (Fin 6)) : Equiv.Perm (Fin (N+1)) :=
  e.trans ((Equiv.sumCongr σ (Equiv.refl J)).trans e.symm)

theorem liftPerm_sign {N : ℕ} {J : Type*} [Fintype J] (e : Fin (N+1)≃Fin 6⊕J)
    (σ : Equiv.Perm (Fin 6)) : sign (liftPerm e σ)=sign σ := by
  classical
  unfold liftPerm
  rw [← Equiv.trans_assoc]
  change sign ((e.symm.symm.trans (Equiv.sumCongr σ (Equiv.refl J))).trans e.symm)=_
  rw [sign_symm_trans_trans,sign_sumCongr]
  simp

theorem cfgPull_merge {N M : ℕ} {J : Type*} (e : Fin (N+1)≃Fin 6⊕J)
    (σ : Equiv.Perm (Fin 6)) (u : Config 5 M) (v : J→Fin (M+1)) :
    cfgPull (liftPerm e σ) (mergeCfg e u v)=mergeCfg e (cfgPull σ u) v := by
  funext i
  cases h:e i <;> simp [cfgPull,liftPerm,mergeCfg,h]

theorem extract_perm {N M : ℕ} {J : Type*} [Fintype J] (e : Fin (N+1)≃Fin 6⊕J)
    (σ : Equiv.Perm (Fin 6)) (v : J→Fin (M+1)) (f : FluxSpace N M) :
    spectatorExtract e v (permFlux (liftPerm e σ) f)=permFlux σ (spectatorExtract e v f) := by
  apply coeffVector_injective
  funext u
  rw [spectatorExtract_coeff,permFlux_coeff,cfgPull_merge,permFlux_coeff,spectatorExtract_coeff]

/-- Every actual spectator extraction of a global fermion/boson
state lies in the genuine local six-particle exchange sector. -/
theorem spectatorExtract_parity {N M p : ℕ} {J : Type*} [Fintype J]
    (e : Fin (N+1)≃Fin 6⊕J) (v : J→Fin (M+1)) (f : FluxSpace N M)
    (hpar : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ f.val=
      (((sign σ:ℤ):P N)^(p-1))*f.val) :
    ∀ σ : Equiv.Perm (Fin 6),
      permFlux σ (spectatorExtract e v f)=(((sign σ:ℤ):ℂ)^(p-1))•spectatorExtract e v f := by
  intro σ
  rw [← extract_perm e σ v f,permFlux_of_parity f hpar,liftPerm_sign,map_smul]

end FQHEResearch.JainA01PhysicalPermutations
