import FQHEResearch.JainA02OriginalSinglet

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA01LowerFlux
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02OriginalSinglet

noncomputable def allOneExp (N : ℕ) : Fin (N+1)→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _=>1)

noncomputable def allX (N : ℕ) : P N := MvPolynomial.monomial (allOneExp N) 1

theorem allX_ne (N : ℕ) : allX N≠0 := by
  intro h
  have he:=congrArg (MvPolynomial.coeff (allOneExp N)) h
  simp [allX] at he

theorem allX_degree (N : ℕ) (i : Fin (N+1)) : MvPolynomial.degreeOf i (allX N)=1 := by
  rw [allX,MvPolynomial.degreeOf_monomial_eq]
  · rfl
  · norm_num

theorem allX_rename (N : ℕ) (σ : Equiv.Perm (Fin (N+1))) :
    MvPolynomial.rename σ (allX N)=allX N := by
  rw [allX,MvPolynomial.rename_monomial]
  have hExp : Finsupp.mapDomain σ (allOneExp N)=allOneExp N := by
    apply Finsupp.ext
    intro i
    obtain ⟨j,rfl⟩:=σ.surjective i
    rw [Finsupp.mapDomain_apply σ.injective]
    rfl
  rw [hExp]

theorem allX_euler (N : ℕ) : globalEuler (allX N)=C ((N+1:ℕ):ℂ)*allX N := by
  unfold globalEuler allX
  rw [vector_euler_monomial]
  congr 2
  simp [subsetDegree,allOneExp]

/-- Original L397 argument, without assuming a state at low
flux. The identical polynomial and all-coordinate shift are both
legitimate eigenvectors in the target low-body kernel. Every target
zero-mode having the same Euler eigenvalue forces the low one zero. -/
theorem lower_flux_no_zero {N M m p : ℕ} (hm : m<M) (g : ℕ→ℝ)
    (hg : ∀ j,2≤j→j≤5→0<g j) (a : ℂ)
    (hE : ∀ f : FluxSpace N M,
      (∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ f.val=
        (((Equiv.Perm.sign σ:ℤ):P N)^(p-1))*f.val) →
      H0 p g (physicalEquiv _ _ f)=0 →
      globalEuler f.val=C a*f.val)
    (f : FluxSpace N m)
    (hpar : ∀ σ : Equiv.Perm (Fin (N+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P N)^(p-1))*f.val)
    (hz : H0 p g (physicalEquiv _ _ f)=0) : f=0 := by
  let v : FluxSpace N M:=⟨f.val,fun i=>le_trans (f.prop i) (Nat.le_of_lt hm)⟩
  let w : FluxSpace N M:=⟨allX N*f.val,by
    intro i
    have h:=MvPolynomial.degreeOf_mul_le i (allX N) f.val
    rw [allX_degree] at h
    have hd:=f.prop i
    omega⟩
  have hrel:=(H0_relative_iff p g hg f).mp hz
  have hv : H0 p g (physicalEquiv N M v)=0 := by
    apply (H0_relative_iff p g hg v).mpr
    exact hrel
  have hw : H0 p g (physicalEquiv N M w)=0 := by
    apply (H0_relative_iff p g hg w).mpr
    intro S hS o ho
    exact Ideal.mul_mem_left _ _ (hrel S hS o ho)
  have hwp (σ : Equiv.Perm (Fin (N+1))) : MvPolynomial.rename σ w.val=
      (((Equiv.Perm.sign σ:ℤ):P N)^(p-1))*w.val := by
    change MvPolynomial.rename σ (allX N*f.val)=_
    rw [map_mul,allX_rename,hpar]
    exact mul_left_comm _ _ _
  have he : globalEuler f.val=C a*f.val:=hE v hpar hv
  have he' : globalEuler (allX N*f.val)=C a*(allX N*f.val):=hE w hwp hw
  have h:=Euler_mul (allX N) f.val ((N+1:ℕ):ℂ) a (allX_euler N) he
  rw [he',map_add,add_mul] at h
  have hh : C ((N+1:ℕ):ℂ)*(allX N*f.val)=0 := by
    linear_combination -h
  letI : NoZeroDivisors (P N):=FQHEResearch.finiteMvPolynomial_noZeroDivisors ℂ _
  have hC : (C ((N+1:ℕ):ℂ):P N)≠0 := by
    have hN : ((N+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero N
    exact fun h=>hN ((MvPolynomial.C_injective (Fin (N+1)) ℂ)
      (h.trans (map_zero (C : ℂ→+*P N)).symm))
  have hF := ((mul_eq_zero.mp hh).resolve_left hC)
  have hf := (mul_eq_zero.mp hF).resolve_left (allX_ne N)
  exact Subtype.ext hf

/-- A01 lower-flux exclusion for all n=k+3>=3, from actual
A02 full Eq13 not merely an abstract singlet assumption. -/
theorem original_lower_flux_no_zero (k p m : ℕ) (hp : 0<p) (hm : m<flux k p)
    (g : ℕ→ℝ) (hg : ∀ j,2≤j→j≤5→0<g j)
    (f : FluxSpace (N k) m)
    (hpar : ∀ σ : Equiv.Perm (Fin (N k+1)),MvPolynomial.rename σ f.val=
      (((Equiv.Perm.sign σ:ℤ):P (N k))^(p-1))*f.val)
    (hz : H0 p g (physicalEquiv _ _ f)=0) : f=0 := by
  apply lower_flux_no_zero hm g hg (((k+3)*flux k p:ℕ):ℂ) _ f hpar hz
  intro F hparF hzF
  have hW:=((original_Eq13 k p hp g hg).2 F).mpr ⟨hparF,hzF⟩
  have h:=all_W_Euler k p hp _ hW
  rw [AlgEquiv.apply_symm_apply] at h
  exact h

end FQHEResearch.JainA01LowerFlux
