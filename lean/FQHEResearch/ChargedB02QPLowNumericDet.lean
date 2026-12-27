import FQHEResearch.ChargedB02QPGlobalCovectorDeterminant
import FQHEResearch.ChargedB02QPLowInterpolation
import FQHEResearch.ChargedOriginalRowSpaceBridge
import FQHEResearch.ChargedBlockMatrix

namespace FQHEResearch
open Polynomial Matrix
open scoped BigOperators

private theorem chargedQPCoeffBound_degree (d : ℕ) (hd : 0<d) (P : ℂ[X])
    (hP : chargedCoeffBound d P) : P.natDegree≤d-1 := by
  by_cases hz : P=0
  · simp [hz]
  · by_contra hn
    have h := hP P.natDegree (by omega)
    rw [coeff_natDegree] at h
    exact (leadingCoeff_ne_zero.mpr hz) h

/-- The exact original two lower covectors at every distinct center,
defined on the actual Eq5 row space, not a hypothetical nonsingular
matrix. -/
noncomputable def chargedQPLowCovectorLinear (m : ℕ) (P : ℂ)
    (z : Fin (m+2)→ℂ) (b : ℂ→ℝ) :
    chargedOriginalRowSpace m P→ₗ[ℂ](Fin 2 × Fin (m+2)→ℂ) where
  toFun R := fun i=>if i.1=0 then R.val.1.eval (z i.2)+
      (b (z i.2):ℂ)*R.val.2.derivative.eval (z i.2) else R.val.2.eval (z i.2)
  map_add' R S := by
    funext i
    change (if i.1=0 then (R.val.1+S.val.1).eval (z i.2)+
        (b (z i.2):ℂ)*(R.val.2+S.val.2).derivative.eval (z i.2)
        else (R.val.2+S.val.2).eval (z i.2)) = _
    by_cases hi : i.1=0 <;>
      simp only [hi,if_true,if_false,Pi.add_apply,Polynomial.eval_add,Polynomial.derivative_add] <;> ring
  map_smul' c R := by
    funext i
    have h1 : (c • R).val.1=C c*R.val.1 := by
      change c • R.val.1=_
      rw [Algebra.smul_def,Polynomial.algebraMap_eq]
    have h2 : (c • R).val.2=C c*R.val.2 := by
      change c • R.val.2=_
      rw [Algebra.smul_def,Polynomial.algebraMap_eq]
    rw [h1,h2]
    by_cases hi : i.1=0 <;>
      simp only [hi,if_true,if_false,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
        Polynomial.eval_mul,Polynomial.eval_C,Polynomial.derivative_C_mul] <;> ring

/-- The low covector map's exact kernel is zero, by the already
kernel-verified original weighted-pole interpolation theorem. -/
theorem chargedQPLowCovectorLinear_injective (m : ℕ) (P : ℂ)
    (z : Fin (m+2)→ℂ) (hz : Function.Injective z) (b : ℂ→ℝ)
    (hP : (∑ w∈Finset.univ.image z,(b w:ℂ))≠P) :
    Function.Injective (chargedQPLowCovectorLinear m P z b) := by
  classical
  let f := chargedQPLowCovectorLinear m P z b
  have hker (R : chargedOriginalRowSpace m P) (hR : f R=0) : R=0 := by
    let S := Finset.univ.image z
    have hc : S.card=m+2 := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ hz,Finset.card_univ,Fintype.card_fin]
    have hA : R.val.1.natDegree≤S.card-1 := by
      rw [hc]
      exact chargedQPCoeffBound_degree (m+2) (by omega) _ R.property.1
    have hB : R.val.2.natDegree≤S.card := by
      rw [hc]
      have hh := chargedQPCoeffBound_degree (m+3) (by omega) _ R.property.2.1
      omega
    have hborder : R.val.1.coeff (S.card-1)= -P*R.val.2.coeff S.card := by
      rw [hc]
      exact R.property.2.2
    have hb (w : ℂ) (hw : w∈S) : R.val.2.eval w=0 := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
      have he := congrFun hR (1,j)
      change (if (1:Fin 2)=0 then R.val.1.eval (z j)+
        (b (z j):ℂ)*R.val.2.derivative.eval (z j) else R.val.2.eval (z j))=0 at he
      simpa using he
    have ha (w : ℂ) (hw : w∈S) :
        R.val.1.eval w+(b w:ℂ)*R.val.2.derivative.eval w=0 := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
      have he := congrFun hR (0,j)
      change (if (0:Fin 2)=0 then R.val.1.eval (z j)+
        (b (z j):ℂ)*R.val.2.derivative.eval (z j) else R.val.2.eval (z j))=0 at he
      simpa only [if_pos rfl] using he
    obtain ⟨ha0,hb0⟩ := chargedB02QP_low_two_shell_kernel S (by omega) b P hP
      R.val.1 R.val.2 hA hB hborder hb ha
    apply Subtype.ext
    exact Prod.ext ha0 hb0
  intro R S he
  change f R=f S at he
  have hz0 : f (R-S)=0 := by rw [map_sub,he,sub_self]
  exact sub_eq_zero.mp (hker (R-S) hz0)

/-- A concrete finite square matrix with injective column action has
nonzero determinant. Reuses the verified constructive linear left
inverse and exact matrix composition, not an unproved spectral fact. -/
theorem chargedQPMatrix_det_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : Function.Injective (chargedMatrixApply M)) : M.det≠0 := by
  classical
  let f := chargedMatrixLinear M
  have hf : Function.Injective f := hM
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  let N : Matrix I I ℂ := chargedLinearMatrix g
  have hleft (x : I→ℂ) : chargedMatrixApply N (chargedMatrixApply M x)=x := by
    rw [chargedLinearMatrix_apply]
    change g (f x)=x
    first
    | exact hg x
    | exact DFunLike.congr_fun hg x
  have hNM : N*M=1 := by
    ext i j
    have h := congrFun (hleft (chargedCoordinateUnit j)) i
    rw [←chargedMatrixApply_comp] at h
    change chargedMatrixApply (N*M : Matrix I I ℂ) (chargedCoordinateUnit j) i=
      chargedCoordinateUnit j i at h
    simpa [chargedMatrixApply,chargedCoordinateUnit,Matrix.one_apply] using h
  intro hz
  have h := congrArg Matrix.det hNM
  rw [Matrix.det_mul,Matrix.det_one,hz,mul_zero] at h
  exact zero_ne_one h

/-- Actual low-shell row matrix, with coordinate units transported
through the exact Eq13 physical row-space bijection. -/
noncomputable def chargedQPLowNumeric (m : ℕ) (P κ : ℂ)
    (hκ : κ=P-((m+2:ℕ):ℂ)/2) (z : Fin (m+2)→ℂ) (b : ℂ→ℝ) :
    Matrix (Fin 2×Fin (m+2)) (Fin 2×Fin (m+2)) ℂ :=
  (Matrix.of (chargedLinearMatrix
    ((chargedQPLowCovectorLinear m P z b).comp (chargedOriginalRowCoordinates m P κ hκ)))).transpose

/-- This is precisely the lower determinant required by Eq9; it
cannot vanish for distinct centers when sum b≠P. -/
theorem chargedQPLowNumeric_det_ne_zero (m : ℕ) (P κ : ℂ)
    (hκ : κ=P-((m+2:ℕ):ℂ)/2) (hκ0 : κ≠0)
    (z : Fin (m+2)→ℂ) (hz : Function.Injective z) (b : ℂ→ℝ)
    (hP : (∑ w∈Finset.univ.image z,(b w:ℂ))≠P) :
    (chargedQPLowNumeric m P κ hκ z b).det≠0 := by
  classical
  let f := (chargedQPLowCovectorLinear m P z b).comp
    (chargedOriginalRowCoordinates m P κ hκ)
  have hf : Function.Injective f :=
    (chargedQPLowCovectorLinear_injective m P z hz b hP).comp
      (chargedOriginalRowCoordinates_bijective m P κ hκ hκ0).1
  have hm : Function.Injective (chargedMatrixApply (chargedLinearMatrix f)) := by
    intro x y he
    apply hf
    simpa only [chargedLinearMatrix_apply] using he
  unfold chargedQPLowNumeric
  rw [Matrix.det_transpose]
  exact chargedQPMatrix_det_ne_zero (Matrix.of (chargedLinearMatrix f)) hm

end FQHEResearch
