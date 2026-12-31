import FQHEResearch.ChargedB09ExteriorSynthesis
import FQHEResearch.ChargedB09ExteriorGrade
import FQHEResearch.ChargedB09JointHW

namespace FQHEResearch.ChargedB09
open MvPolynomial
open scoped InnerProductSpace
open JainA02HighestWeightDegree JainA02OriginalSinglet JainA02RelativeIdeal
open JainA02FluxOperators JainA02GlobalRaise

noncomputable def exteriorDegree {k h : ℕ} (S : ExteriorRows k h) : ℤ :=
  56 + (exteriorOrbitSum S : ℤ) - (exteriorLevelSum S : ℤ)

theorem physical_slater_coeff_bound (W : Fin 8 → Operator) (d : Fin 8 →₀ ℕ)
    (hn : MvPolynomial.coeff d (Promotion.slater (q:=7) (m:=3) 2 W) ≠ 0) :
    ∀ i, d i < 18 := by
  intro i
  by_contra! hi
  apply hn
  unfold Promotion.slater
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro e _
  rw [MvPolynomial.coeff_monomial]
  have he : chargedExponentVector (fun j => (e j).val) ≠ d := by
    intro h
    have ht : (e i).val = d i := congrArg (fun f : Fin 8 →₀ ℕ => f i) h
    have hb := (e i).isLt
    omega
  simp [he,Ne.symm he]

theorem exteriorSlater_euler {k h : ℕ} (S : ExteriorRows k h) :
    globalEuler (exteriorSlater S) = (exteriorDegree S : ℂ) • exteriorSlater S := by
  ext d
  rw [globalEuler,vector_euler_coeff,MvPolynomial.coeff_smul,smul_eq_mul]
  by_cases hn : MvPolynomial.coeff d (exteriorSlater S) = 0
  · simp [hn]
  · let e : Fin 8 → Fin 18 := fun i => ⟨d i,physical_slater_coeff_bound _ d hn i⟩
    have hde : chargedExponentVector (fun i => (e i).val) = d := by
      ext i
      rfl
    have hg : (∑ i, (e i).val) + exteriorLevelSum S = 56+exteriorOrbitSum S := by
      by_contra hne
      apply hn
      rw [← hde,exteriorSlater,literal_coeff]
      exact orbital_slater_grade_zero
        (fun i => level k (exteriorPick S i).val) (fun i => orbit (exteriorPick S i).val) e hne
    have he : (subsetDegree Finset.univ d : ℤ) = exteriorDegree S := by
      unfold subsetDegree exteriorDegree
      change (↑(∑ i : Fin 8, (e i).val) : ℤ) =
        56 + (exteriorOrbitSum S : ℤ) - (exteriorLevelSum S : ℤ)
      omega
    have he' : (subsetDegree Finset.univ d : ℂ) = (exteriorDegree S : ℂ) := by exact_mod_cast he
    rw [he']

noncomputable def eulerMap : Promotion.State 7 →ₗ[ℂ] Promotion.State 7 where
  toFun := globalEuler
  map_add' x y := vector_add Finset.univ 1 x y
  map_smul' c x := by
    simp only [globalEuler,MvPolynomial.smul_eq_C_mul,RingHom.id_apply]
    exact JainA02PhysicalSU2.vector_C_mul Finset.univ 1 c x

noncomputable def exteriorDegreeMatrix (k h : ℕ) :
    Matrix (ExteriorRows k h) (ExteriorRows k h) ℂ :=
  Matrix.diagonal (fun S => (exteriorDegree S : ℂ))

noncomputable def exteriorDegreeAction (k h : ℕ) :
    ExteriorHilbert k h →ₗ[ℂ] ExteriorHilbert k h :=
  Matrix.toEuclideanLin (exteriorDegreeMatrix k h)

theorem exteriorDegree_selfAdjoint (k h : ℕ) :
    Matrix.conjTranspose (exteriorDegreeMatrix k h) = exteriorDegreeMatrix k h := by
  ext i j
  by_cases he : i=j
  · subst j; simp [exteriorDegreeMatrix]
  · simp [exteriorDegreeMatrix,he,Ne.symm he]

theorem exteriorDegree_adjoint (k h : ℕ) (x y : ExteriorHilbert k h) :
    ⟪x,exteriorDegreeAction k h y⟫_ℂ = ⟪exteriorDegreeAction k h x,y⟫_ℂ := by
  have he : exteriorDegreeAction k h = LinearMap.adjoint (exteriorDegreeAction k h) := by
    unfold exteriorDegreeAction
    conv_lhs => rw [← exteriorDegree_selfAdjoint]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  conv_rhs => rw [he]
  exact (LinearMap.adjoint_inner_left _ _ _).symm

theorem exteriorDegree_apply (k h : ℕ) (x : ExteriorHilbert k h) (S : ExteriorRows k h) :
    exteriorDegreeAction k h x S = (exteriorDegree S : ℂ)*x S := by
  simp [exteriorDegreeAction,Matrix.toEuclideanLin_apply,exteriorDegreeMatrix,
    Matrix.mulVec,dotProduct]
  rw [Finset.sum_eq_single S]
  · simp [Matrix.diagonal]
  · intro T _ hne
    simp [Matrix.diagonal,Ne.symm hne]
  · simp

theorem exteriorSynthesis_degree (k h : ℕ) (x : ExteriorHilbert k h) :
    exteriorSynthesis k h (exteriorDegreeAction k h x) =
      eulerMap (exteriorSynthesis k h x) := by
  change (∑ S, (exteriorDegreeAction k h x S / sqrtGauge S) • exteriorSlater S) =
    eulerMap (∑ S, (x S / sqrtGauge S) • exteriorSlater S)
  rw [map_sum]
  simp_rw [map_smul]
  have he (S : ExteriorRows k h) : eulerMap (exteriorSlater S) =
      (exteriorDegree S : ℂ) • exteriorSlater S := exteriorSlater_euler S
  simp_rw [he,smul_smul,exteriorDegree_apply]
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  ring

/-- Highest weight and original angular grade lift together. The
support condition is a consequence of a true diagonal weight action. -/
theorem exteriorSynthesis_fixed_HW_lift (k h L : ℕ) (hk : k ≤ 14)
    (y : Promotion.State 7) (hy : y ∈ LinearMap.range (exteriorSynthesis k h))
    (hraise : globalRaise y = 0) (heuler : globalEuler y = C ((68-L : ℤ):ℂ)*y)
    (hL : L ≤ 68) :
    ∃ x : ExteriorHilbert k h, exteriorSynthesis k h x = y ∧ exteriorUpAction k h x = 0 ∧
      ∀ S, x S ≠ 0 → ExteriorGrade S L := by
  have hE : eulerMap y = ((68-L : ℤ):ℂ) • y := by
    change globalEuler y = _
    simpa [MvPolynomial.smul_eq_C_mul] using heuler
  obtain ⟨x,hFx,hAx,hDx⟩ := equivariant_joint_peak_lift
    (exteriorSynthesis k h) (exteriorUpAction k h) (exteriorDownAction k h)
    (exteriorDegreeAction k h) (raiseLinear (N:=7) Finset.univ)
    (lowerLinear (N:=7) 17 Finset.univ) eulerMap
    (exteriorSynthesis_raise k h hk) (exteriorSynthesis_lower k h hk)
    (exteriorSynthesis_degree k h) (exterior_actions_adjoint k h)
    (exteriorDegree_adjoint k h) y ((68-L : ℤ):ℂ) hy hraise hE
  refine ⟨x,hFx,hAx,?_⟩
  intro S hn
  have he := congrArg (fun v : ExteriorHilbert k h => v S) hDx
  change exteriorDegreeAction k h x S = (((68-L : ℤ):ℂ) • x) S at he
  rw [exteriorDegree_apply] at he
  simp only [PiLp.smul_apply,smul_eq_mul] at he
  have hd : (exteriorDegree S : ℂ) = ((68-L : ℤ):ℂ) := by
    apply mul_right_cancel₀ hn
    exact he
  have hd' : exteriorDegree S = (68-L : ℤ) := by exact_mod_cast hd
  unfold exteriorDegree at hd'
  unfold ExteriorGrade
  omega

end FQHEResearch.ChargedB09
