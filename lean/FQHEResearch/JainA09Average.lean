import FQHEResearch.JainA09Orbit
import FQHEResearch.JainA09Haar

/-! Paper I, §26. Normalized Haar average on the compact
rotation image of the physical cluster representation. -/

open MeasureTheory
namespace FQHEResearch.JainA09Average
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA09Rule
open FQHEResearch.JainA09Pole
open FQHEResearch.JainA09Rotations
open FQHEResearch.JainA09Orbit
open FQHEResearch.JainA09Haar

variable {N M : ℕ} (S : Finset (Fin (N+1)))

scoped instance rotationMeasurable (M : ℕ) : MeasurableSpace (GroupAt S M) :=
  borel (GroupAt S M)

scoped instance rotationBorel (M : ℕ) : BorelSpace (GroupAt S M) := ⟨rfl⟩

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (A : H N M →L[ℂ] F)

/-- Each integrand is the actual operator (A U)† (A U). -/
noncomputable def twirl : H N M →ₗ[ℂ] H N M :=
  (average (fun g : GroupAt S M => A.comp (act S g))).toLinearMap

theorem twirl_form (x : H N M) :
    (@inner ℂ _ _ x (twirl S A x)).re =
      ∫ g : GroupAt S M, ‖A (act S g x)‖^2 ∂normalized (GroupAt S M) :=
  average_form (continuous_const.clm_comp (act_continuous S)) x

theorem twirl_nonneg (x : H N M) : 0 ≤ (@inner ℂ _ _ x (twirl S A x)).re := by
  rw [twirl_form]
  exact integral_nonneg (fun _ => sq_nonneg _)

theorem twirl_zero (x : H N M) :
    twirl S A x = 0 ↔ ∀ g : GroupAt S M, A (act S g x) = 0 :=
  average_zero (continuous_const.clm_comp (act_continuous S)) x

theorem twirl_form_zero (x : H N M) (hz : (@inner ℂ _ _ x (twirl S A x)).re = 0) :
    twirl S A x = 0 := by
  rw [twirl_zero]
  intro g
  by_contra hn
  let f : GroupAt S M → ℝ := fun u => ‖A (act S u x)‖^2
  have hc : Continuous f :=
    (A.continuous.comp ((act_continuous S).clm_apply continuous_const)).norm.pow 2
  have hi : Integrable f (normalized (GroupAt S M)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos := integral_pos_of_integrable_nonneg_nonzero (x:=g) hc hi
    (fun _ => sq_nonneg _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  rw [twirl_form] at hz
  exact hpos.ne' hz

theorem twirl_pole (t : ℕ) (U : Submodule ℂ (H N M)) (x : H N M)
    (htest : ∀ g : GroupAt S M, A (act S g x) = 0 ↔ pole S t (act S g x) ∈ U) :
    twirl S A x = 0 ↔ x ∈ accepted S t U := by
  rw [twirl_zero,← rotated_pole_iff]
  exact forall_congr' htest

end FQHEResearch.JainA09Average
