import FQHEResearch.ChargedMultiplyMatrix
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedMatrixApply {I J : Type*} [Fintype J]
    (M : I→J→ℂ) (x : J→ℂ) : I→ℂ :=
  fun i=>∑ j, (M i j*x j)

noncomputable def chargedMatrixLinear {I J : Type*} [Fintype J]
    (M : I→J→ℂ) : (J→ℂ)→ₗ[ℂ](I→ℂ) where
  toFun := chargedMatrixApply M
  map_add' x y := by
    funext i
    simp [chargedMatrixApply, mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [chargedMatrixApply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring

noncomputable def chargedCoordinateUnit {I : Type*} [DecidableEq I] (j : I) : I→ℂ :=
  fun i=>if i=j then 1 else 0

theorem chargedCoordinateUnit_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (x : I→ℂ) :
    (∑ j, (x j • chargedCoordinateUnit j))=x := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chargedCoordinateUnit]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    simp [Ne.symm hne]
  · simp

noncomputable def chargedLinearMatrix {I J : Type*} [DecidableEq J]
    (L : (J→ℂ)→ₗ[ℂ](I→ℂ)) : I→J→ℂ :=
  fun i j=>L (chargedCoordinateUnit j) i

theorem chargedLinearMatrix_apply {I J : Type*} [Fintype J] [DecidableEq J]
    (L : (J→ℂ)→ₗ[ℂ](I→ℂ)) (x : J→ℂ) :
    chargedMatrixApply (chargedLinearMatrix L) x=L x := by
  funext i
  have h := congrArg (fun v : J→ℂ=>L v i) (chargedCoordinateUnit_expansion x)
  change L (∑ j, (x j • chargedCoordinateUnit j)) i = L x i at h
  rw [map_sum] at h
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  unfold chargedMatrixApply chargedLinearMatrix
  simpa only [mul_comm] using h

/-- The concrete coefficient W matrix has a matrix left inverse. -/
theorem chargedMultiplyMatrix_left_inverse {a d : ℕ}
    (W : Polynomial ℂ) (hW : W≠0) (hd : 0<d) (ha : W.natDegree+d≤a) :
    ∃ N : Fin d→Fin a→ℂ,
      ∀ x : Fin d→ℂ, chargedMatrixApply N
        (chargedMatrixApply (chargedMultiplyMatrix W) x)=x := by
  classical
  let f := chargedMatrixLinear (chargedMultiplyMatrix W : Fin a→Fin d→ℂ)
  have hf : Function.Injective f := chargedMultiplyMatrix_injective W hW hd ha
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  let N := chargedLinearMatrix g
  refine ⟨N,?_⟩
  intro x
  rw [chargedLinearMatrix_apply]
  change g (f x)=x
  first
  | exact hg x
  | exact DFunLike.congr_fun hg x

/-- MN fixes every vector genuinely in the W multiplication range. -/
theorem chargedMultiplyMatrix_range_fixed {a d : ℕ} (W : Polynomial ℂ)
    (hW : W≠0) (hd : 0<d) (ha : W.natDegree+d≤a) :
    ∃ N : Fin d→Fin a→ℂ, ∀ y : Fin a→ℂ,
      (∃ x : Fin d→ℂ,y=chargedMatrixApply (chargedMultiplyMatrix W) x) →
      chargedMatrixApply (chargedMultiplyMatrix W) (chargedMatrixApply N y)=y := by
  obtain ⟨N,hN⟩ := chargedMultiplyMatrix_left_inverse W hW hd ha
  refine ⟨N,?_⟩
  intro y hy
  obtain ⟨x,rfl⟩ := hy
  rw [hN]

end FQHEResearch
