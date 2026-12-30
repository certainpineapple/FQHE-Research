import FQHEResearch.StaticD02Occupied

/-! A missing-orbital state evaluated as the actual many-body Slater determinant. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

def orbitValue (b : Label m) (s : Axis × Axis) : ℂ :=
  ∑ a, orbitMatrix m a b * mode s a

theorem orbit_state (k : Level m) :
    (levelBasis m k).val =
      realization 1 (wave 1 m (singletonTable m
        (fun a => orbitMatrix m a (orbitIndex m k))).val) :=
  congrArg Subtype.val (orbit_column k).symm

theorem orbit_evaluation (b : Label m) (s : Sample 1) :
    wave 1 m (singletonTable m (fun a => orbitMatrix m a b)).val s =
      orbitValue b (s 0) := by
  rw [wave_apply, ← (Equiv.funUnique (Fin 1) (Label m)).symm.sum_comp]
  change (∑ a : Label m, orbitMatrix m a b * ∏ i, mode (s i) a) = _
  simp [orbitValue]

def orbitalMatrix (S : chargedWedgeIndex (m+2) n) (s : Sample n) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => orbitValue (chargedWedgeTuple S i) (s j)

theorem slater_det (S : chargedWedgeIndex (m+2) n) (s : Sample n) :
    wave n m (slater S).val s = (orbitalMatrix S s).det := by
  let A : Matrix (Fin n) (Label m) ℂ := fun i b =>
    if chargedWedgeTuple S i = b then 1 else 0
  let B : Matrix (Label m) (Fin n) ℂ := fun b j => orbitValue b (s j)
  have he : A * B = orbitalMatrix S s := by
    ext i j
    simp [Matrix.mul_apply, A, B, orbitalMatrix]
  rw [slater_wave, ← he]
  exact chargedWedgeTensor_det_mul A B

theorem hole_lift (p : ℕ) (h : q+2 = 2*m+4) (k : Level m) (s : Sample (q+1)) :
    wave _ _ (table _ _ _ (parent p m q (slater (occupied h k)))) s =
      delta (q := q) u v s ^ p * (orbitalMatrix (occupied h k) s).det := by
  rw [parent_wave, ContinuousMap.mul_apply, ContinuousMap.pow_apply, slater_det]

end
end FQHEResearch.StaticD02
