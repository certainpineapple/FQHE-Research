import FQHEResearch.JainA07Resolution

/-! Eq. (105). A change of cluster and spectator labels contributes
the same character to the bra and ket. Its squared modulus is one
for both choices of exchange statistics. -/

open Equiv
open scoped ComplexConjugate
namespace FQHEResearch.JainA07
open JainA01PhysicalPermutations JainA02PhysicalAdjoint JainA02FluxBasis
open JainA02PhysicalHilbert JainA08Occupation JainA06

variable {N k p M : ℕ} {J J' : Type*}
  (e : Fin (N+1) ≃ Fin (k+1) ⊕ J) (e' : Fin (N+1) ≃ Fin (k+1) ⊕ J')

def relabel (τ : J ≃ J') : Perm (Fin (N+1)) :=
  e.trans ((sumCongr (Equiv.refl _) τ).trans e'.symm)

theorem pull_relabel (τ : J ≃ J') (u : Config k M) (v : J' → Fin (M+1)) :
    cfgPull (relabel e e' τ) (mergeCfg e' u v) = mergeCfg e u (v ∘ τ) := by
  funext i
  cases h : e i <;> simp [cfgPull,relabel,mergeCfg,h]

theorem coherent_smul (q : Direction k M) (a : ℂ) (f : H k M) (x t : ℝ) :
    coherent q (a • f) x t = a * coherent q f x t := by
  simp only [coherent,sectionValue,angular,read,inner_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem local_phase (q : Direction k M) (a : ℤˣ) (r : ℕ) (f g : H k M) (x t : ℝ) :
    localPair q (((a:ℤ):ℂ)^r • f) (((a:ℤ):ℂ)^r • g) x t = localPair q f g x t := by
  rw [localPair,localPair,coherent_smul,coherent_smul,map_mul,map_pow,map_intCast,
    mul_mul_mul_comm,← mul_pow,← Int.cast_mul,← Units.val_mul,Int.units_mul_self,
    Units.val_one,Int.cast_one,one_pow,one_mul]

variable [Fintype J] [Fintype J']

theorem slice_relabel (τ : J ≃ J') {f : FluxSpace N M} (hf : Statistics p f.val)
    (v : J' → Fin (M+1)) :
    sliceH e (v ∘ τ) (physicalEquiv N M f) =
      (((Perm.sign (relabel e e' τ):ℤ):ℂ)^(p-1)) • sliceH e' v (physicalEquiv N M f) := by
  rw [sliceH_apply,sliceH_apply,← map_smul,← map_smul,← permFlux_of_parity f hf]
  apply congrArg (physicalEquiv k M)
  apply coeffVector_injective
  funext u
  rw [slice_coeff,slice_coeff,permFlux_coeff,pull_relabel]

theorem spectator_relabel (τ : J ≃ J') (v : J' → Fin (M+1)) :
    spectatorWeight (v ∘ τ) = spectatorWeight v :=
  Equiv.prod_comp τ (fun j => orbitalWeight M (v j))

theorem contact_relabel [DecidableEq J] [DecidableEq J'] (q : Direction k M)
    {f g : FluxSpace N M} (hf : Statistics p f.val) (hg : Statistics p g.val) (x t : ℝ) :
    contact e q (physicalEquiv N M f) (physicalEquiv N M g) x t =
      contact e' q (physicalEquiv N M f) (physicalEquiv N M g) x t := by
  let τ : J ≃ J' := Fintype.equivOfCardEq (by
    have h := Fintype.card_congr (e.symm.trans e')
    rw [Fintype.card_sum,Fintype.card_sum] at h
    omega)
  let ρ : (J' → Fin (M+1)) ≃ (J → Fin (M+1)) := arrowCongr τ.symm (Equiv.refl _)
  rw [contact,contact,← ρ.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  rw [show ρ v = v ∘ τ from rfl,spectator_relabel,
    slice_relabel e e' τ hf,slice_relabel e e' τ hg,local_phase]

end FQHEResearch.JainA07