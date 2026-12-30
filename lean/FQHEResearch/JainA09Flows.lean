import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Paper I, §26. Stability under the angular infinitesimal
generator is exactly stability under its one-parameter group. -/

open NormedSpace Filter
open scoped Topology
namespace FQHEResearch.JainA09Flows

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable (V : Submodule ℂ E) (A : E →L[ℂ] E)

def Preserves : Prop := ∀ x ∈ V, A x ∈ V

omit [CompleteSpace E] in
theorem closed_preserves : IsClosed {B : E →L[ℂ] E | Preserves V B} := by
  have he : {B : E →L[ℂ] E | Preserves V B} =
      ⋂ x : V, {B : E →L[ℂ] E | B x.val ∈ V} := by
    ext B
    simp only [Set.mem_setOf_eq,Set.mem_iInter,Subtype.forall,Preserves]
  rw [he]
  apply isClosed_iInter
  intro x
  exact V.closed_of_finiteDimensional.preimage (ContinuousLinearMap.apply ℂ E x.val).continuous

theorem preserves_exp (h : Preserves V A) (t : ℝ) : Preserves V (exp ℝ (t • A)) := by
  intro x hx
  have hp (n : ℕ) : ((t • A)^n) x ∈ V := by
    induction n with
    | zero => rw [pow_zero]; exact hx
    | succ n ih =>
      rw [pow_succ']
      exact V.smul_of_tower_mem t (h _ ih)
  let F := ContinuousLinearMap.apply ℂ E x
  have hs := (exp_series_hasSum_exp' (𝕂:=ℝ) (t • A)).map F F.continuous
  apply V.closed_of_finiteDimensional.mem_of_tendsto hs
  exact Eventually.of_forall fun s =>
    V.sum_mem (fun n _ => V.smul_of_tower_mem ((n.factorial:ℝ)⁻¹) (hp n))

theorem preserves_generator (h : ∀ t : ℝ, Preserves V (exp ℝ (t • A))) :
    Preserves V A := by
  have hder : HasDerivAt (fun t : ℝ => exp ℝ (t • A)) A 0 := by
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const A (0:ℝ)
  apply (closed_preserves V).mem_of_tendsto hder.tendsto_slope_zero
  refine Eventually.of_forall ?_
  intro t x hx
  exact V.smul_of_tower_mem (t⁻¹) (V.sub_mem (h (0+t) x hx) (h 0 x hx))

theorem flow_iff : Preserves V A ↔ ∀ t : ℝ, Preserves V (exp ℝ (t • A)) :=
  ⟨preserves_exp V A,preserves_generator V A⟩

end FQHEResearch.JainA09Flows
