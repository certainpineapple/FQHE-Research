import FQHEResearch.ChargedB03Local
import FQHEResearch.JainA05Eigenspace

/-! The upper bound for the kernel of the original positive
Hamiltonian on the physical exchange sector. -/

namespace FQHEResearch.SingleHole
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert
open JainA01OriginalHamiltonian JainA05LocalKernel JainA05Eigenspace JainA09Coefficients

noncomputable def kernel (N M p : ℕ) (g : ℕ → ℝ) (g6 : ℝ) : Submodule ℂ (H N M) :=
  sector p (originalH p g g6) 0

variable {N n M p : ℕ} {g : ℕ → ℝ} {g6 : ℝ}
  (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)

include hg hg6

theorem kernel_iff (f : FluxSpace N M) :
    physicalEquiv _ _ f ∈ kernel N M p g g6 ↔
    f.val ∈ K N p ∧ ∀ S, QAt p S (physicalEquiv _ _ f) = 0 := by
  rw [kernel,sector_mem,zero_smul,originalH_zero_iff p g g6 hg hg6,K_physical p g hg]
  tauto

theorem kernel_contact (hn : 4 ≤ n) (hp : 1 ≤ p) (f : FluxSpace (2*n) M)
    (hf : physicalEquiv _ _ f ∈ kernel (2*n) M p g g6) :
    Contact n p f.val := by
  obtain ⟨hK,hQ⟩ := (kernel_iff hg hg6 _).mp hf
  cases p with
  | zero => omega
  | succ m =>
    apply contact_of_probe
    exact fun _ he => physical_probe (by omega) hK hQ he

theorem kernel_le (hn : 4 ≤ n) (hp : 1 ≤ p) (hM : M ≤ flux n p) :
    Module.finrank ℂ (kernel (2*n) M p g g6) ≤ 3*n := by
  let A := polynomial (2*n) M
  have hi : Function.Injective A :=
    Subtype.val_injective.comp (physicalEquiv _ _).symm.injective
  rw [(Submodule.equivMapOfInjective A hi (kernel (2*n) M p g g6)).finrank_eq]
  apply dimension_le hn hp
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨f,rfl⟩ := (physicalEquiv _ _).surjective x
    unfold A
    rw [polynomial_apply]
    exact ((kernel_iff hg hg6 f).mp hx).1
  · rintro _ ⟨x,_,rfl⟩ i
    exact (((physicalEquiv _ _).symm x).prop i).trans hM
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨f,rfl⟩ := (physicalEquiv _ _).surjective x
    unfold A
    rw [polynomial_apply]
    exact kernel_contact hg hg6 hn hp f hx

end FQHEResearch.SingleHole
