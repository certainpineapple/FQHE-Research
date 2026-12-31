import FQHEResearch.ChargedF05Integrate
import FQHEResearch.ChargedF05Weight
import FQHEResearch.ChargedF05ReadBoundary

/-! W.F. The ordered chamber functional annihilates the boundary readout. -/

open Function MeasureTheory MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows JainDifferencePrime

variable {n p : ℕ}

def mass (n : ℕ) (hp : 2 ≤ p) : P n →ₗ[ℂ] ℂ where
  toFun F := ∫ x in chamber (n+1), density p x * value x F
  map_add' F G := by
    simp only [value,map_add,mul_add]
    exact integral_add (chamber_integrable ((continuous_density hp).mul (continuous_value F)))
      (chamber_integrable ((continuous_density hp).mul (continuous_value G)))
  map_smul' a F := by
    simp only [value,smul_eq_C_mul,map_mul,eval_C,RingHom.id_apply,smul_eq_mul,
      mul_left_comm _ a]
    exact integral_const_mul _ _

theorem mass_jacobi (hp : 2 ≤ p) (i : Fin (n+1)) (H : P n)
    (hH : ∀ j, i ≠ j → difference i j ∣ H) :
    mass n hp (jacobi p i H) = 0 := by
  apply chamber_primitive _ (primitive p i H) i
    ((continuous_density hp).mul (continuous_value _))
    (((continuous_density hp).mul ((continuous_value (Q i)).pow 2)).mul (continuous_value H))
    _ (primitive_deriv p i H)
  rintro x t (rfl|rfl|⟨j,hj,rfl⟩)
  · simp [primitive,Q_value]
  · simp [primitive,Q_value]
  · obtain ⟨G,rfl⟩ := hH j hj
    simp [primitive,value,difference,update_of_ne hj.symm]

theorem exact_mass (hp : 2 ≤ p) : exactSpan n p ≤ LinearMap.ker (mass n hp) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,H,hH,rfl⟩
  exact mass_jacobi hp i H hH

theorem read_mass (hp : 2 ≤ p) {F : P (n+4)} (hf : F ∈ U (n+4) p)
    (hg : IsHomogeneous F (target p (n+5))) :
    ∃ G : P n, mass n hp G = 0 ∧ readPairs p F = common n p * G := by
  have hin : derivativeSpan n p ≤ (exactSpan n p).map (LinearMap.mul ℂ (P n) (common n p)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r,i,j,h,rfl⟩
    obtain ⟨G,hG,he⟩ := sweep_exact hp r i j h
    exact ⟨G,hG,he.symm⟩
  obtain ⟨G,hG,he⟩ := hin (read_grade (by omega) hf hg)
  exact ⟨G,exact_mass hp hG,he.symm⟩

end FQHEResearch.OrbitalWindow
