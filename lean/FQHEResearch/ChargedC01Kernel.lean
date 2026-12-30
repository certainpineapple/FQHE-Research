import FQHEResearch.ChargedC01Subset

/-! Paper II, (C.1). Unlimited collections of local tests use the
common nullspace in the statistics sector. For finite lists it is
the kernel of the actual positively weighted sphere Hamiltonian. -/

namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert
open JainA05LocalRows JainA05Eigenspace JainA05Alternant JainA08Occupation
open JainA06 JainA10Separation

variable {n p F : ℕ} {I : Type} (L : I → Term F)

noncomputable def common (n p : ℕ) : Submodule ℂ (H n F) :=
  sector p 0 0 ⊓ ⨅ i, ⨅ S : Finset (Fin (n+1)), LinearMap.ker (onSubset (L i).dir S)

theorem common_mem (f : FluxSpace n F) :
    physicalEquiv _ _ f ∈ common L n p ↔ Statistics p f.val ∧ Kernel L (physicalEquiv _ _ f) := by
  simp only [common,Submodule.mem_inf,sector_mem,LinearMap.zero_apply,zero_smul,
    true_and,Submodule.mem_iInf,LinearMap.mem_ker,Kernel,Satisfies]

theorem common_eq_sector [Fintype I] (g : I → ℝ) (hg : ∀ i, 0 < g i) :
    common L n p = sector p (hamiltonian L g) 0 := by
  ext x
  obtain ⟨f,rfl⟩ := (physicalEquiv n F).surjective x
  rw [common_mem,sector_mem,zero_smul,hamiltonian_zero_iff _ _ hg,and_comm]

theorem U_le_common (hp : 1 ≤ p) (h : ∀ i, Admissible hp (L i).dir) :
    spherePart F (U n p) ≤ common L n p := by
  intro x hx
  obtain ⟨f,rfl⟩ := (physicalEquiv n F).surjective x
  rw [spherePart_mem] at hx
  exact (common_mem L _).mpr ⟨U_statistics hp hx,fun i => (h i).satisfies f hx⟩

theorem U_hamiltonian [Fintype I] (hp : 1 ≤ p) (h : ∀ i, Admissible hp (L i).dir)
    (g : I → ℝ) (hg : ∀ i, 0 < g i) (f : FluxSpace n F) (hf : f.val ∈ U n p) :
    Statistics p f.val ∧ hamiltonian L g (physicalEquiv _ _ f) = 0 := by
  rw [hamiltonian_zero_iff L g hg,← common_mem]
  exact U_le_common L hp h ((spherePart_mem f).mpr hf)

/-- Dimension transfer to any physical zero or same-energy subspace. -/
theorem capped_finrank_le {V : Submodule ℂ (H n F)}
    (hv : spherePart F (U n p) ≤ V) :
    Module.finrank ℂ (U n p ⊓ FluxSpace n F : Submodule ℂ (P n)) ≤ Module.finrank ℂ V := by
  let W := U n p ⊓ FluxSpace n F
  let j : W →ₗ[ℂ] FluxSpace n F := Submodule.inclusion inf_le_right
  let a := ((physicalEquiv _ _).toLinearMap.comp j).codRestrict V
    (fun x => hv ((spherePart_mem (j x)).mpr x.prop.1))
  apply LinearMap.finrank_le_finrank_of_injective (f:=a)
  intro x y he
  have hj := (physicalEquiv n F).injective
    (show physicalEquiv n F (j x) = physicalEquiv n F (j y) from congrArg Subtype.val he)
  have hj' := congrArg Subtype.val hj
  exact Subtype.ext hj'

theorem common_finrank (hp : 1 ≤ p) (h : ∀ i, Admissible hp (L i).dir) :
    Module.finrank ℂ (U n p ⊓ FluxSpace n F : Submodule ℂ (P n)) ≤
      Module.finrank ℂ (common L n p) :=
  capped_finrank_le (U_le_common L hp h)

end FQHEResearch.ChargedC01
