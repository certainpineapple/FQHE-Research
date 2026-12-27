import FQHEResearch.LaughlinE04Polar

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open Matrix
variable {R : Type} [CommRing R] {a b : ℕ}

def bracket (z w : R × R) : R := z.1 * w.2 - z.2 * w.1

def within (z : Fin a → R × R) : R := ∏ i, ∏ j ∈ Ioi i, bracket (z i) (z j)

/-- The full pair product on a+b spinors, with north labels preceding south labels. -/
def onSphere (z : Fin a → R × R) (w : Fin b → R × R) (m : ℕ) :=
  (within z * within w * ∏ j, ∏ i, bracket (z i) (w j)) ^ m

theorem south_chart (y : Fin b → R) :
    within (fun i => (y i,1)) = (-1) ^ b.choose 2 * deltaAt y := by
  have h (i j : Fin b) : bracket (y i,1) (y j,1) = (-1)*(y j - y i) := by
    simp [bracket]
  simp only [within, h, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum,
    pairCount, deltaAt]

/-- Direct chart substitution in the spherical Laughlin state. Changing
the order of southern orbitals amounts to one global sign. -/
theorem sphere_polar_wave (a b m : ℕ) :
    onSphere (fun i => (1,xCoord a b i)) (fun j => (yCoord a b j,1)) m =
      (-1) ^ (b.choose 2 * m) * polarWave a b m := by
  have hn : within (fun i => (1,xCoord a b i)) = deltaAt (xCoord a b) := by
    simp [within, bracket, deltaAt]
  rw [onSphere, south_chart, hn, polarWave, pow_mul, ← mul_pow]
  simp only [bracket, one_mul]
  ring

variable {ι κ : Type}

/-- Nonzero normalization and phase changes preserve the complex rank. -/
theorem scale_rank [Fintype κ] (A : Matrix ι κ ℂ) {z : ℂ} (hz : z ≠ 0) :
    (z • A).rank = A.rank := by
  have h (j : κ) : (z • A).col j = z • A.col j := rfl
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  apply congrArg (fun S : Submodule ℂ (ι → ℂ) => Module.finrank ℂ S)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply (Submodule.smul_mem_iff _ hz).mp
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self j)

theorem scaled_density_rank [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
    {z : ℂ} (hz : z ≠ 0) :
    ((z • complexMatrix A) * (z • complexMatrix A)ᴴ).rank = (density A).rank := by
  have h : z * star z ≠ 0 := mul_ne_zero hz (by simpa using hz)
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  exact scale_rank _ h

end FQHEResearch.LaughlinE04
