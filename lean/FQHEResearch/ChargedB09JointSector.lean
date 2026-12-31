import FQHEResearch.ChargedB09ExteriorEuler
import FQHEResearch.ChargedB09HighestMatrix
import Mathlib.Data.Fintype.Sigma

/-! A single finite direct sum over exactly specified exterior sectors.
Projection kernel elements may mix sectors; the simultaneous physical
HW lift is therefore applied to the total synthesis, not separately
to its summands. -/
namespace FQHEResearch.ChargedB09
open scoped InnerProductSpace
open JainA02FluxOperators JainA02RelativeIdeal JainA02PhysicalSU2
open JainA02GlobalRaise JainA02OriginalSinglet

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (K H : I → ℕ)

abbrev JointConfig := Σ i : I, ExteriorRows (K i) (H i)
abbrev JointHilbert := EuclideanSpace ℂ (JointConfig K H)

noncomputable def blockMatrix
    (M : ∀ i, Matrix (ExteriorRows (K i) (H i)) (ExteriorRows (K i) (H i)) ℂ) :
    Matrix (JointConfig K H) (JointConfig K H) ℂ :=
  fun a b => if he : b.1=a.1 then M a.1 a.2 (he ▸ b.2) else 0

theorem blockMatrix_adjoint
    (M N : ∀ i, Matrix (ExteriorRows (K i) (H i)) (ExteriorRows (K i) (H i)) ℂ)
    (h : ∀ i, Matrix.conjTranspose (M i) = N i) :
    Matrix.conjTranspose (blockMatrix K H M) = blockMatrix K H N := by
  ext a b
  rcases a with ⟨i,S⟩
  rcases b with ⟨j,T⟩
  by_cases he : i=j
  · subst j
    have hh := congrArg (fun A => A S T) (h i)
    simpa only [blockMatrix,dif_pos rfl,Matrix.conjTranspose_apply] using hh
  · simp [Matrix.conjTranspose_apply,blockMatrix,he,Ne.symm he]

noncomputable def jointAction
    (M : ∀ i, Matrix (ExteriorRows (K i) (H i)) (ExteriorRows (K i) (H i)) ℂ) :
    JointHilbert K H →ₗ[ℂ] JointHilbert K H :=
  Matrix.toEuclideanLin (blockMatrix K H M)

noncomputable def restrictBlock (i : I) :
    JointHilbert K H →ₗ[ℂ] ExteriorHilbert (K i) (H i) where
  toFun x := (WithLp.equiv 2 _).symm (fun S => x ⟨i,S⟩)
  map_add' _ _ := by ext S; rfl
  map_smul' _ _ := by ext S; rfl

theorem restrictBlock_apply (i : I) (x : JointHilbert K H) (S : ExteriorRows (K i) (H i)) :
    restrictBlock K H i x S = x ⟨i,S⟩ := rfl

theorem jointAction_apply
    (M : ∀ i, Matrix (ExteriorRows (K i) (H i)) (ExteriorRows (K i) (H i)) ℂ)
    (x : JointHilbert K H) (i : I) (S : ExteriorRows (K i) (H i)) :
    jointAction K H M x ⟨i,S⟩ = ∑ T : ExteriorRows (K i) (H i), M i S T * x ⟨i,T⟩ := by
  classical
  simp [jointAction,Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp [blockMatrix]
  · intro j _ hji
    simp [blockMatrix,hji]
  · simp

theorem restrictBlock_jointAction
    (M : ∀ i, Matrix (ExteriorRows (K i) (H i)) (ExteriorRows (K i) (H i)) ℂ)
    (x : JointHilbert K H) (i : I) :
    restrictBlock K H i (jointAction K H M x) =
      Matrix.toEuclideanLin (M i) (restrictBlock K H i x) := by
  ext S
  rw [restrictBlock_apply,jointAction_apply]
  simp [Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct,restrictBlock_apply]

noncomputable def jointUp := jointAction K H (fun i => normalizedUp (K i) (H i))
noncomputable def jointDown := jointAction K H (fun i => normalizedDown (K i) (H i))
noncomputable def jointDegree := jointAction K H (fun i => exteriorDegreeMatrix (K i) (H i))

theorem joint_actions_adjoint (x y : JointHilbert K H) :
    ⟪x,jointUp K H y⟫_ℂ = ⟪jointDown K H x,y⟫_ℂ := by
  have he : jointDown K H = LinearMap.adjoint (jointUp K H) := by
    unfold jointUp jointDown jointAction
    rw [← blockMatrix_adjoint K H _ _ (fun i => normalized_adjoint_matrix (K i) (H i)),
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [he]
  exact (LinearMap.adjoint_inner_left _ _ _).symm

theorem joint_degree_adjoint (x y : JointHilbert K H) :
    ⟪x,jointDegree K H y⟫_ℂ = ⟪jointDegree K H x,y⟫_ℂ := by
  have he : jointDegree K H = LinearMap.adjoint (jointDegree K H) := by
    unfold jointDegree jointAction
    conv_lhs => rw [← blockMatrix_adjoint K H _ _ (fun i => exteriorDegree_selfAdjoint (K i) (H i))]
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  conv_rhs => rw [he]
  exact (LinearMap.adjoint_inner_left _ _ _).symm

noncomputable def jointSynthesis : JointHilbert K H →ₗ[ℂ] Promotion.State 7 :=
  ∑ i, (exteriorSynthesis (K i) (H i)).comp (restrictBlock K H i)

theorem jointSynthesis_apply (x : JointHilbert K H) :
    jointSynthesis K H x = ∑ i, exteriorSynthesis (K i) (H i) (restrictBlock K H i x) := by
  simp [jointSynthesis,LinearMap.sum_apply]

theorem jointSynthesis_up (hk : ∀ i, K i ≤ 14) (x : JointHilbert K H) :
    jointSynthesis K H (jointUp K H x) =
      raiseLinear (N:=7) Finset.univ (jointSynthesis K H x) := by
  rw [jointSynthesis_apply,jointSynthesis_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [jointUp,restrictBlock_jointAction]
  exact exteriorSynthesis_raise (K i) (H i) (hk i) (restrictBlock K H i x)

theorem jointSynthesis_down (hk : ∀ i, K i ≤ 14) (x : JointHilbert K H) :
    jointSynthesis K H (jointDown K H x) =
      lowerLinear (N:=7) 17 Finset.univ (jointSynthesis K H x) := by
  rw [jointSynthesis_apply,jointSynthesis_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [jointDown,restrictBlock_jointAction]
  exact exteriorSynthesis_lower (K i) (H i) (hk i) (restrictBlock K H i x)

theorem jointSynthesis_degree (x : JointHilbert K H) :
    jointSynthesis K H (jointDegree K H x) =
      eulerMap (jointSynthesis K H x) := by
  rw [jointSynthesis_apply,jointSynthesis_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [jointDegree,restrictBlock_jointAction]
  exact exteriorSynthesis_degree (K i) (H i) (restrictBlock K H i x)

/-- A physical HW in the total projected span admits one joint lift.
Every block of that lift has the true sparse Highest and correct grade
conditions, so cancellation of non-HW images across sectors is not
silently ruled out. -/
theorem jointSynthesis_HW_lift (hk : ∀ i, K i ≤ 14) (L : ℕ) (hL : L ≤ 68)
    (y : Promotion.State 7) (hy : y ∈ LinearMap.range (jointSynthesis K H))
    (hraise : globalRaise y = 0) (heuler : globalEuler y = MvPolynomial.C ((68-L : ℤ):ℂ)*y) :
    ∃ x : JointHilbert K H, jointSynthesis K H x = y ∧
      ∀ i, Highest (K i) (sparseExteriorVector (K i) (H i) (restrictBlock K H i x)) ∧
        ∀ S, restrictBlock K H i x S ≠ 0 → ExteriorGrade S L := by
  have hE : eulerMap y = ((68-L : ℤ):ℂ) • y := by
    change globalEuler y = _
    simpa [MvPolynomial.smul_eq_C_mul] using heuler
  obtain ⟨x,hFx,hAx,hDx⟩ := equivariant_joint_peak_lift
    (jointSynthesis K H) (jointUp K H) (jointDown K H) (jointDegree K H)
    (raiseLinear (N:=7) Finset.univ) (lowerLinear (N:=7) 17 Finset.univ) eulerMap
    (jointSynthesis_up K H hk) (jointSynthesis_down K H hk)
    (jointSynthesis_degree K H) (joint_actions_adjoint K H) (joint_degree_adjoint K H)
    y ((68-L : ℤ):ℂ) hy hraise hE
  refine ⟨x,hFx,fun i => ⟨?_,?_⟩⟩
  · apply sparseExteriorVector_highest
    change Matrix.toEuclideanLin (normalizedUp (K i) (H i)) (restrictBlock K H i x) = _
    have he := restrictBlock_jointAction K H (fun j => normalizedUp (K j) (H j)) x i
    change restrictBlock K H i (jointUp K H x) = _ at he
    rw [hAx,map_zero] at he
    exact he.symm
  · intro S hn
    have he := congrArg (fun v : JointHilbert K H => restrictBlock K H i v S) hDx
    change restrictBlock K H i (jointDegree K H x) S =
      restrictBlock K H i (((68-L : ℤ):ℂ) • x) S at he
    rw [jointDegree,restrictBlock_jointAction K H (fun j => exteriorDegreeMatrix (K j) (H j)) x i] at he
    change exteriorDegreeAction (K i) (H i) (restrictBlock K H i x) S = _ at he
    rw [exteriorDegree_apply] at he
    have ht : (exteriorDegree S : ℂ) = ((68-L : ℤ):ℂ) := by
      apply mul_right_cancel₀ hn
      simpa only [map_smul,PiLp.smul_apply,smul_eq_mul] using he
    have ht' : exteriorDegree S = (68-L : ℤ) := by exact_mod_cast ht
    unfold exteriorDegree at ht'
    unfold ExteriorGrade
    omega

end FQHEResearch.ChargedB09
