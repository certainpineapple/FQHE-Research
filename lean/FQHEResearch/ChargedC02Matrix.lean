import FQHEResearch.ChargedC02Branch
import FQHEResearch.JainA05RankStabilityBasis

/-! C02. A fixed subspace in the kernel along a cofinal sequence
lies in the kernel at all large fluxes. The matrix itself need not
converge. The output space can be larger than the input subspace. -/

open Polynomial Filter Matrix
namespace FQHEResearch.ChargedC02.Branch

variable {R : Type} [CommRing R] [Algebra ℂ[X] R]
  {ι κ : Type} [Fintype ι] [Fintype κ] (B : Branch R)

noncomputable def matrix (M : Matrix ι κ R) (F : ℕ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => B.value F (M i j)

noncomputable def rowSum (M : Matrix ι κ R) (x : κ → ℂ) (i : ι) : R :=
  ∑ j, algebraMap ℂ[X] R (C (x j)) * M i j

omit [Fintype ι] in
theorem entry (M : Matrix ι κ R) (x : κ → ℂ) (i : ι) :
    ∀ᶠ F in atTop, B.value F (rowSum M x i) = (B.matrix M F).mulVecLin x i := by
  have hs : ∀ᶠ F in atTop, ∀ j, B.value F (algebraMap ℂ[X] R (C (x j)) * M i j) =
      x j * B.value F (M i j) := eventually_all.mpr fun j => B.smul _ _
  filter_upwards [B.sum Finset.univ (fun j => algebraMap ℂ[X] R (C (x j)) * M i j),hs]
    with F he h
  unfold rowSum
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  exact (h j).trans (mul_comm _ _)

variable [IsDomain R] {φ : ℕ → ℕ}

theorem vector_zero (M : Matrix ι κ R) (hφ : Tendsto φ atTop atTop) (x : κ → ℂ)
    (hx : ∀ᶠ k in atTop, (B.matrix M (φ k)).mulVecLin x = 0) :
    ∀ᶠ F in atTop, (B.matrix M F).mulVecLin x = 0 := by
  simp only [funext_iff,Pi.zero_apply,eventually_all]
  intro i
  have ha : rowSum M x i = 0 := by
    apply B.eq_zero_of_cofinal hφ
    filter_upwards [hx,hφ.eventually (B.entry M x i)] with k hz he
    rw [he,hz,Pi.zero_apply]
  filter_upwards [B.entry M x i,B.zero] with F he hz
  rw [← he,ha,hz]

theorem kernel_transfer (M : Matrix ι κ R) (hφ : Tendsto φ atTop atTop)
    (S : Submodule ℂ (κ → ℂ))
    (h : ∀ x ∈ S, ∀ᶠ k in atTop, (B.matrix M (φ k)).mulVecLin x = 0) :
    ∀ᶠ F in atTop, S ≤ LinearMap.ker (B.matrix M F).mulVecLin := by
  let e := Module.finBasis ℂ S
  have hs : ∀ᶠ F in atTop, ∀ i, (B.matrix M F).mulVecLin (e i).val = 0 :=
    eventually_all.mpr fun i => B.vector_zero M hφ _ (h _ (e i).prop)
  filter_upwards [hs] with F hF
  have hz : (B.matrix M F).mulVecLin.comp S.subtype = 0 := e.ext fun i => hF i
  intro x hx
  exact DFunLike.congr_fun hz (⟨x,hx⟩ : S)

end FQHEResearch.ChargedC02.Branch
