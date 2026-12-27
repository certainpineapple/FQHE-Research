import FQHEResearch.JainA05RankStability

/-! Paper I, §12. Independent changes of the input and output
descendant bases. The fixed matrices B j specify where a given entry
of A_M acts, including repeated copies on different descendants. -/

open Filter Matrix
open scoped Topology
namespace FQHEResearch.JainA05RankStability

variable {𝕜 α X Y D J : Type*} [NontriviallyNormedField 𝕜]
  [Fintype X] [DecidableEq X] [Fintype Y]

section Readout

variable (L : Matrix Y X 𝕜 →ₗ[𝕜] (D → 𝕜)) (B : J → Matrix Y X 𝕜)

/-- U has output basis columns, V has input basis columns.
L takes all fixed probes and J indexes formal unknown entries. -/
noncomputable def measurement (U : Matrix Y Y 𝕜) (V : Matrix X X 𝕜) :
    Matrix D J 𝕜 :=
  Matrix.of fun d j => L (U * B j * V⁻¹) d

variable [Fintype J]

theorem measurement_mulVec (U : Matrix Y Y 𝕜) (V : Matrix X X 𝕜) (x : J → 𝕜) :
    measurement L B U V *ᵥ x = L (U * (∑ j, x j • B j) * V⁻¹) := by
  funext d
  simp only [Matrix.mulVec, dotProduct, measurement, Matrix.of_apply, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

theorem measurement_injective_iff (U : Matrix Y Y 𝕜) (V : Matrix X X 𝕜) :
    Function.Injective (measurement L B U V).mulVec ↔
      ∀ x : J → 𝕜, L (U * (∑ j, x j • B j) * V⁻¹) = 0 → x = 0 := by
  change Function.Injective (measurement L B U V).mulVecLin ↔ _
  rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  simp_rw [measurement_mulVec]

end Readout

section Convergence

variable {l : Filter α} {V : α → Matrix X X 𝕜} {V₀ : Matrix X X 𝕜}

theorem inverse_tendsto (hV : Tendsto V l (𝓝 V₀)) (h₀ : IsUnit V₀) :
    Tendsto (fun a => (V a)⁻¹) l (𝓝 V₀⁻¹) := by
  have hdet : V₀.det ≠ 0 := (V₀.isUnit_iff_isUnit_det.mp h₀).ne_zero
  have h : ContinuousAt Ring.inverse V₀.det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  exact (continuousAt_matrix_inv V₀ h).tendsto.comp hV

variable [CompleteSpace 𝕜]

theorem eventually_unit (hV : Tendsto V l (𝓝 V₀)) (h₀ : IsUnit V₀) :
    ∀ᶠ a in l, IsUnit (V a) := by
  have he (i j : X) : Tendsto (fun a => V a i j) l (𝓝 (V₀ i j)) :=
    ((continuous_id.matrix_elem i j).tendsto V₀).comp hV
  have hi := eventually_injective he (Matrix.mulVec_injective_iff_isUnit.mpr h₀)
  exact hi.mono fun _ h => Matrix.mulVec_injective_iff_isUnit.mp h

variable {U : α → Matrix Y Y 𝕜} {U₀ : Matrix Y Y 𝕜}
  (L : Matrix Y X 𝕜 →ₗ[𝕜] (D → 𝕜)) (B : J → Matrix Y X 𝕜)

omit [DecidableEq X] in
private theorem readout_continuous : Continuous L := by
  letI : FiniteDimensional 𝕜 (Matrix Y X 𝕜) := Module.Finite.matrix
  exact L.continuous_of_finiteDimensional

omit [DecidableEq X] [CompleteSpace 𝕜] in
private theorem product_continuous (j : J) :
    Continuous (fun w : Matrix Y Y 𝕜 × Matrix X X 𝕜 => w.1 * B j * w.2) := by
  have hleft : Continuous (fun w : Matrix Y Y 𝕜 × Matrix X X 𝕜 => w.1 * B j) :=
    continuous_fst.matrix_mul continuous_const
  exact hleft.matrix_mul continuous_snd

/-- Entrywise convergence of the test matrix follows from convergence
of the two frames and nonsingularity of the limiting input frame. -/
theorem measurement_tendsto (hU : Tendsto U l (𝓝 U₀)) (hV : Tendsto V l (𝓝 V₀))
    (h₀ : IsUnit V₀) (d : D) (j : J) :
    Tendsto (fun a => measurement L B (U a) (V a) d j) l (𝓝 (measurement L B U₀ V₀ d j)) := by
  have hw := hU.prodMk_nhds (inverse_tendsto hV h₀)
  have hprod := ((product_continuous B j).tendsto (U₀,V₀⁻¹)).comp hw
  dsimp only [Function.comp_def] at hprod
  have he := ((readout_continuous L).tendsto (U₀ * B j * V₀⁻¹)).comp hprod
  have hd := tendsto_pi_nhds.mp he d
  simpa only [Function.comp_def, measurement, Matrix.of_apply] using hd

variable [DecidableEq Y] [Fintype D] [Fintype J]

/-- If the planar readout separates the unknowns, both frames remain
bases and the same readout separates the unknowns for large shells. -/
theorem eventually_separates (hU : Tendsto U l (𝓝 U₀)) (hV : Tendsto V l (𝓝 V₀))
    (hu : IsUnit U₀) (hv : IsUnit V₀)
    (hP : ∀ x : J → 𝕜, L (U₀ * (∑ j, x j • B j) * V₀⁻¹) = 0 → x = 0) :
    ∀ᶠ a in l, IsUnit (U a) ∧ IsUnit (V a) ∧
      ∀ x : J → 𝕜, L (U a * (∑ j, x j • B j) * (V a)⁻¹) = 0 → x = 0 := by
  have hinj := (measurement_injective_iff L B U₀ V₀).mpr hP
  have h := eventually_injective (measurement_tendsto L B hU hV hv) hinj
  filter_upwards [eventually_unit hU hu, eventually_unit hV hv, h] with a ha hb hc
  exact ⟨ha, hb, (measurement_injective_iff L B _ _).mp hc⟩

end Convergence

end FQHEResearch.JainA05RankStability
