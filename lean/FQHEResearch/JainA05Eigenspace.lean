import FQHEResearch.JainA05BodySum
import FQHEResearch.JainA01OriginalHamiltonian
import FQHEResearch.JainA08RootValue

/-! Paper I, §8. The target and the same-energy subspace in the
physical exchange sector. The target is the unnormalized Jain polynomial. -/

open Equiv.Perm
namespace FQHEResearch.JainA05Eigenspace
open FQHEResearch.JainA05Cutoff
open FQHEResearch.JainA08Graph
open FQHEResearch.JainA08RootValue
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.JainA03PhysicalCusp

theorem native_mem (k p : ℕ) (hp : 1 ≤ p) : physicalNative k p ∈ Z k p := by
  have h := hatState_zero k p (p-1) hp
  rw [hat_eq_native k p hp] at h
  have hn : (normScale k p (p-1) : ℂ) ≠ 0 := by exact_mod_cast native_normScale_ne k p hp
  have he := (Z k p).smul_mem (normScale k p (p-1) : ℂ)⁻¹ h
  rwa [inv_smul_smul₀ hn] at he

noncomputable def toSphere (k p : ℕ) : Z k p →ₗ[ℂ] H (N k) (flux k p) :=
  (physicalEquiv _ _).toLinearMap.comp (ZtoFlux k p)

theorem toSphere_injective (k p : ℕ) : Function.Injective (toSphere k p) :=
  (physicalEquiv _ _).injective.comp (ZtoFlux_injective k p)

noncomputable def target (k p : ℕ) (hp : 1 ≤ p) : H (N k) (flux k p) :=
  toSphere k p ⟨physicalNative k p,native_mem k p hp⟩

theorem target_ne (k p : ℕ) (hp : 1 ≤ p) : target k p hp ≠ 0 := by
  intro h
  have he : physicalNative k p = 0 := congrArg Subtype.val
    (toSphere_injective k p (show toSphere k p ⟨physicalNative k p,native_mem k p hp⟩ =
      toSphere k p 0 by rw [map_zero]; exact h))
  have hc := hatState_root k p (p-1) hp
  rw [hat_eq_native k p hp,he,smul_zero,MvPolynomial.coeff_zero] at hc
  exact pow_ne_zero _ (parameter_ne _) hc.symm

/-- No restriction on spin is imposed in the eigenspace definition. -/
noncomputable def sector {m M : ℕ} (p : ℕ) (A : SphereOp m M) (E : ℂ) :
    Submodule ℂ (H m M) :=
  LinearMap.ker (A - E • LinearMap.id) ⊓
    ⨅ σ : Equiv.Perm (Fin (m+1)), LinearMap.ker (permH σ - (((sign σ : ℤ) : ℂ)^(p-1)) • LinearMap.id)

theorem sector_mem {m M : ℕ} (p : ℕ) (A : SphereOp m M) (E : ℂ) (f : FluxSpace m M) :
    physicalEquiv _ _ f ∈ sector p A E ↔
      A (physicalEquiv _ _ f) = E • physicalEquiv _ _ f ∧ Statistics p f.val := by
  simp only [sector,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero,Submodule.mem_iInf]
  apply and_congr_right
  intro _
  constructor
  · intro h σ
    have he := h σ
    rw [permH,transport_apply,← map_smul] at he
    have hp := congrArg Subtype.val ((physicalEquiv _ _).injective he)
    rw [permFlux_val] at hp
    rw [hp]
    change (((sign σ : ℤ) : ℂ)^(p-1)) • f.val = _
    rw [Algebra.smul_def,map_pow,map_intCast]
  · intro hf σ
    rw [permH,transport_apply,permFlux_of_parity f hf,map_smul]

theorem sector_bound (k p : ℕ) (hp : 1 ≤ p) (A : SphereOp (N k) (flux k p)) (E : ℂ)
    (hA : ∀ f : Z k p, A (toSphere k p f) = E • toSphere k p f) :
    (N k+1+2)/4 ≤ Module.finrank ℂ (sector p A E) := by
  let J := (toSphere k p).codRestrict (sector p A E) (fun f =>
    (sector_mem p A E (ZtoFlux k p f)).mpr ⟨hA f,f.prop.parity⟩)
  have hj : Function.Injective J := fun _ _ h => toSphere_injective k p (congrArg Subtype.val h)
  have h := LinearMap.finrank_le_finrank_of_injective hj
  have hd : Module.finrank ℂ (Z k p) = (k+3+1)/2 := graph_finrank (count_eq k) p hp
  rw [hd] at h
  exact le_trans (by unfold N; omega) h

end FQHEResearch.JainA05Eigenspace
