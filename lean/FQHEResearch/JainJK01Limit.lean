import FQHEResearch.JainJK02Original
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators Topology
open Filter
namespace FQHEResearch.JainJK01Limit
open JainJK02Original JainJK02Curve JainA02ActualCurve
open JainA02OriginalEq4 JainA02OriginalEq13 JainA02PhysicalHilbert JainA02FluxBasis
open JainCuspNormal

/-- The actual polynomial curve embedded linearly in the finite
normalized sphere basis at fixed electronic flux. -/
noncomputable def curveEmbedding (k p : ℕ) (hp : 0<p) :
    W k p→ₗ[ℂ] H (N k) (flux k p) :=
  (physicalEquiv _ _).toLinearMap.comp ((ZtoFlux k p).comp
    ((ZpairEquiv k p).toLinearMap.comp (Submodule.inclusion (original_W_eq_Z k p hp).1.le)))

theorem curve_embedding_eq (k p : ℕ) (hp : 0<p) (t : ℂ) :
    curveEmbedding k p hp (curveState k p hp t)=
      physicalEquiv _ _ (physicalCurve k p hp t) := rfl

/-- Continuity in the physical Hilbert norm, not just pointwise
evaluation at distinct coordinate tuples. Each coefficient of
the finite-dimensional curve has the already actual polynomial
section from original Eq4. -/
theorem physical_curve_continuous (k p : ℕ) (hp : 0<p) :
    Continuous (fun t : ℂ=>physicalEquiv _ _ (physicalCurve k p hp t)) := by
  letI : FiniteDimensional ℂ (W k p) := Module.finite_of_finrank_pos
    (by rw [(original_W_eq_Z k p hp).2.1]; omega)
  let B:=Module.finBasis ℂ (W k p)
  let L:=curveEmbedding k p hp
  have he (t : ℂ) :
      physicalEquiv _ _ (physicalCurve k p hp t)=
        ∑ i,(original_Eq4_equiv k p hp (B.coord i)).val.eval t • L (B i) := by
    rw [← curve_embedding_eq]
    change L (curveState k p hp t)=_
    calc
      _ = L (∑ i, B.repr (curveState k p hp t) i • B i) :=
        congrArg L (B.sum_repr (curveState k p hp t)).symm
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul]
        congr 1
        exact curveState_value k p hp t (B.coord i)
  simp_rw [he]
  exact continuous_finset_sum _ fun i _=>
    (original_Eq4_equiv k p hp (B.coord i)).val.continuous.smul continuous_const

theorem physical_parameter_limit :
    Tendsto physicalParameter atTop (𝓝 (3:ℂ)) := by
  have hr : Tendsto (fun q : ℕ=>(q:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun q=>by linarith : ∀ q : ℕ,(q:ℝ)≤(q:ℝ)+1)
      tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun q : ℕ=>(1:ℝ)/((q:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have h3 := (tendsto_const_nhds (x:=(3:ℝ))).add h0
  rw [add_zero] at h3
  have H := Complex.continuous_ofReal.continuousAt.tendsto.comp h3
  convert H using 1
  funext q
  simp [physicalParameter,Function.comp_def,Complex.ofReal_add,Complex.ofReal_div]

theorem native_to_curve_endpoint (k p : ℕ) (hp : 0<p) :
    Tendsto (fun q : ℕ=>physicalEquiv _ _
      (physicalCurve k p hp (physicalParameter q))) atTop
      (𝓝 (physicalEquiv _ _ (physicalCurve k p hp 3))) :=
  (physical_curve_continuous k p hp).continuousAt.tendsto.comp physical_parameter_limit

end FQHEResearch.JainJK01Limit
