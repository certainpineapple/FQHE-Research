import FQHEResearch.ChargedB09ExteriorRaise
import FQHEResearch.ChargedB09ExteriorNormalized
import FQHEResearch.ChargedB09HWLift
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace FQHEResearch.ChargedB09
open scoped InnerProductSpace
open JainA02FluxOperators JainA02RelativeIdeal JainA02PhysicalSU2 JainA02GlobalRaise

abbrev ExteriorHilbert (k h : ℕ) := EuclideanSpace ℂ (ExteriorRows k h)

noncomputable def exteriorUpAction (k h : ℕ) :
    ExteriorHilbert k h →ₗ[ℂ] ExteriorHilbert k h :=
  Matrix.toEuclideanLin (normalizedUp k h)

noncomputable def exteriorDownAction (k h : ℕ) :
    ExteriorHilbert k h →ₗ[ℂ] ExteriorHilbert k h :=
  Matrix.toEuclideanLin (normalizedDown k h)

theorem exterior_up_apply (k h : ℕ) (x : ExteriorHilbert k h) (S : ExteriorRows k h) :
    exteriorUpAction k h x S = ∑ T, normalizedUp k h S T * x T := by
  simp [exteriorUpAction,Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct]

theorem exterior_down_apply (k h : ℕ) (x : ExteriorHilbert k h) (T : ExteriorRows k h) :
    exteriorDownAction k h x T = ∑ S, normalizedDown k h T S * x S := by
  simp [exteriorDownAction,Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct]

theorem exterior_actions_adjoint (k h : ℕ) (x y : ExteriorHilbert k h) :
    ⟪x,exteriorUpAction k h y⟫_ℂ = ⟪exteriorDownAction k h x,y⟫_ℂ := by
  have he : exteriorDownAction k h = LinearMap.adjoint (exteriorUpAction k h) := by
    unfold exteriorDownAction exteriorUpAction
    rw [← normalized_adjoint_matrix,Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [he]
  exact (LinearMap.adjoint_inner_left _ _ _).symm

/-- Actual synthesis of a polynomial from normalized exterior
coordinates. Division by the positive square-root gauge restores the
literal integer-coefficient monomial exterior basis. -/
noncomputable def exteriorSynthesis (k h : ℕ) :
    ExteriorHilbert k h →ₗ[ℂ] Promotion.State 7 where
  toFun x := ∑ S, (x S / sqrtGauge S) • exteriorSlater S
  map_add' x y := by
    simp only [PiLp.add_apply,add_div,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [PiLp.smul_apply,smul_eq_mul,mul_div_assoc,Finset.smul_sum,smul_smul,
      RingHom.id_apply]

/-- Actual raising intertwiner on arbitrary normalized exterior
vectors, assembled from the already specified matrix columns. -/
theorem exteriorSynthesis_raise (k h : ℕ) (hk : k ≤ 14)
    (x : ExteriorHilbert k h) :
    exteriorSynthesis k h (exteriorUpAction k h x) =
      raiseLinear (N:=7) Finset.univ (exteriorSynthesis k h x) := by
  change (∑ S, (exteriorUpAction k h x S / sqrtGauge S) • exteriorSlater S) =
    raiseLinear (N:=7) Finset.univ (∑ S, (x S / sqrtGauge S) • exteriorSlater S)
  rw [map_sum]
  simp_rw [map_smul]
  have he (S : ExteriorRows k h) : raiseLinear (N:=7) Finset.univ (exteriorSlater S) =
      ∑ T : ExteriorRows k h, (exteriorUpN T S : ℂ) • exteriorSlater T :=
    exteriorSlater_raise hk S
  simp_rw [he,Finset.smul_sum,smul_smul,exterior_up_apply,Finset.sum_div,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  unfold normalizedUp exteriorUpMatrix
  field_simp [sqrtGauge_ne S,sqrtGauge_ne T] <;> ring

theorem exteriorSynthesis_lower (k h : ℕ) (hk : k ≤ 14)
    (x : ExteriorHilbert k h) :
    exteriorSynthesis k h (exteriorDownAction k h x) =
      lowerLinear (N:=7) 17 Finset.univ (exteriorSynthesis k h x) := by
  change (∑ T, (exteriorDownAction k h x T / sqrtGauge T) • exteriorSlater T) =
    lowerLinear (N:=7) 17 Finset.univ (∑ T, (x T / sqrtGauge T) • exteriorSlater T)
  rw [map_sum]
  simp_rw [map_smul]
  have he (T : ExteriorRows k h) : lowerLinear (N:=7) 17 Finset.univ (exteriorSlater T) =
      ∑ S : ExteriorRows k h, (exteriorDownN S T : ℂ) • exteriorSlater S :=
    exteriorSlater_lower hk T
  simp_rw [he,Finset.smul_sum,smul_smul,exterior_down_apply,Finset.sum_div,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  congr 1
  unfold normalizedDown exteriorDownMatrix
  field_simp [sqrtGauge_ne S,sqrtGauge_ne T] <;> ring

/-- Genuine highest-weight preimage in this finite exterior sector,
with no assumption of injectivity of the projected physical map. -/
theorem exteriorSynthesis_HW_lift (k h : ℕ) (hk : k ≤ 14)
    (y : Promotion.State 7) (hy : y ∈ LinearMap.range (exteriorSynthesis k h))
    (hraise : globalRaise y = 0) :
    ∃ x : ExteriorHilbert k h, exteriorSynthesis k h x = y ∧ exteriorUpAction k h x = 0 :=
  equivariant_peak_lift (exteriorSynthesis k h) (exteriorUpAction k h) (exteriorDownAction k h)
    (raiseLinear (N:=7) Finset.univ) (lowerLinear (N:=7) 17 Finset.univ)
    (exteriorSynthesis_raise k h hk) (exteriorSynthesis_lower k h hk)
    (exterior_actions_adjoint k h) y hy hraise

end FQHEResearch.ChargedB09
