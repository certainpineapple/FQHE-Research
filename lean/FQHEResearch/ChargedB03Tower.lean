import FQHEResearch.ChargedB03Taylor
import FQHEResearch.ChargedB03SixFunctional
import FQHEResearch.JainA09Profile
import FQHEResearch.JainA09Spectator

/-! The descendant tests on a six-particle slice. All the iterated
derivatives are needed for non-singlet states. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02GlobalRaise
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02LadderAlgebra
open JainA01LocalRieszDirection JainA05LocalKernel JainA09Internal JainA09SixLocal
open JainA09Profile

variable {M p : ℕ}

noncomputable def tower (p : ℕ) : Submodule ℂ (P 5) :=
  ⨅ r : ℕ, LinearMap.ker ((ell p).comp ((raiseLinear Finset.univ : Module.End ℂ (P 5)) ^ r))

theorem tower_iff (F : P 5) : F ∈ tower p ↔
    ∀ r : ℕ, ell p (((raiseLinear Finset.univ : Module.End ℂ (P 5)) ^ r) F) = 0 := by
  simp only [tower,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]

theorem tower_push {F : P 5} (hf : F ∈ tower p) (c : ℂ) : test p (push c F) = 0 := by
  have hr (g : P 5) (hg : g ∈ tower p) : globalRaise g ∈ tower p := by
    rw [tower_iff] at hg ⊢
    intro r
    have h := hg (r+1)
    rw [pow_succ,Module.End.mul_apply] at h
    exact h
  have h := (tower_iff _).mp (push_mem _ hr c hf) 0
  rw [pow_zero,Module.End.one_apply] at h
  exact h

theorem local_K (f : FluxSpace 5 M) :
    f.val ∈ K 5 p ↔ physicalEquiv _ _ f ∈ exchangeSpace p M ⊓ internal Finset.univ p := by
  rw [Submodule.mem_inf,exchange_iff,internal_mem,K_iff]
  simp only [Finset.subset_univ,forall_const,relativeH_mem]

theorem raise_K {F : P 5} (hf : F ∈ K 5 p) : globalRaise F ∈ K 5 p := by
  let f : FluxSpace 5 F.totalDegree := ⟨F,degreeOf_le_totalDegree F⟩
  have hi := (exchange_invariant p F.totalDegree).inf (internal_invariant _ p)
  have h := hi.raise _ ((local_K f).mp hf)
  rw [transport_apply,← local_K] at h
  exact h

set_option maxHeartbeats 420000 in
theorem descent_test (hp : 0 < p) (f : FluxSpace 5 M) (hf : f.val ∈ K 5 p) (r : ℕ) :
    @inner ℂ _ _ (descent (transport (lowerFlux Finset.univ)) r (localDirection p M))
      (physicalEquiv _ _ f) =
    ell p (((raiseLinear Finset.univ : Module.End ℂ (P 5)) ^ r) f.val) := by
  induction r generalizing f with
  | zero =>
    have h := (local_K f).mp hf
    rw [descent,localDirection_inner p M hp _ h.1 (internal_high hp h),
      pow_zero,Module.End.one_apply,ellLocal,LinearEquiv.symm_apply_apply]
    rfl
  | succ r ih =>
    rw [descent,← transport_raise_adjoint,transport_apply,ih (raiseFlux Finset.univ f) (raise_K hf),
      pow_succ,Module.End.mul_apply]
    rfl

end FQHEResearch.SingleHole.Six
