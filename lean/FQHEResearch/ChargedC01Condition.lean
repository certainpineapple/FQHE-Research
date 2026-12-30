import FQHEResearch.ChargedC01Kernel
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Construct the Riesz direction from a fixed functional on polynomial
highest weights. Restrict first to the statistics sector and the flux cap.
If this restriction vanishes, its Riesz vector is automatically zero. -/

namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert
open JainA01HighestProjection JainA01OriginalHamiltonian
open JainA05Eigenspace JainA02OriginalEq13 JainA08Occupation JainA06

structure Condition where
  k : ℕ
  m : ℕ
  test : P k →ₗ[ℂ] ℂ

namespace Condition
noncomputable section
variable (c : Condition) (p F : ℕ)

def peaks : Submodule ℂ (H c.k F) :=
  peakSpace Finset.univ c.m ⊓ sector p 0 0

def restricted : c.peaks p F →ₗ[ℂ] ℂ :=
  c.test.comp ((FluxSpace c.k F).subtype.comp
    ((physicalEquiv c.k F).symm.toLinearMap.comp (c.peaks p F).subtype))

def vector : c.peaks p F :=
  (InnerProductSpace.toDual ℂ (c.peaks p F)).symm (c.restricted p F).toContinuousLinearMap

def direction : Direction c.k F := ⟨c.m,(c.vector p F).val,(c.vector p F).prop.1⟩

def term : Term F := ⟨c.k,c.direction p F⟩

theorem duality (f : FluxSpace c.k F) (hf : Statistics p f.val)
    (hm : physicalEquiv _ _ f ∈ peakSpace Finset.univ c.m) :
    reading (c.direction p F) f.val = c.test f.val := by
  have hs : physicalEquiv _ _ f ∈ sector p 0 0 := by
    rw [sector_mem,LinearMap.zero_apply,zero_smul]
    exact ⟨rfl,hf⟩
  let x : c.peaks p F := ⟨physicalEquiv _ _ f,hm,hs⟩
  rw [reading_inner]
  change @inner ℂ (c.peaks p F) _ (c.vector p F) x = _
  rw [vector,InnerProductSpace.toDual_symm_apply]
  change c.test ((physicalEquiv _ _).symm (physicalEquiv _ _ f)).val = _
  rw [LinearEquiv.symm_apply_apply]

theorem represents : Represents p c.test (c.direction p F) := by
  intro f hf hm
  rw [c.duality p F f hf hm]

variable {p}

/-- Only the sum of projectors of this one condition is assumed
to annihilate the closed shell. Its threshold can depend on c. -/
def Closed (hp : 1 ≤ p) : Prop :=
  ∃ B, ∀ n ≥ B, hamiltonian (fun _ : Unit => c.term p (flux n p)) (fun _ => 1)
    (target n p hp) = 0

theorem admissible {hp : 1 ≤ p} (hc : c.Closed hp) :
    Admissible hp (c.term p F).dir := by
  obtain ⟨B,hB⟩ := hc
  refine ⟨c.test,c.represents p F,B,fun n hn =>
    ⟨c.direction p (flux n p),rfl,c.represents p _,?_⟩⟩
  exact (hamiltonian_zero_iff (fun _ : Unit => c.term p (flux n p)) (fun _ => 1)
    (fun _ => zero_lt_one) _).mp (hB n hn) ()

end
end Condition
end FQHEResearch.ChargedC01
