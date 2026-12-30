import FQHEResearch.StaticD02Projection

/-! B.4 transfers to the very same static operator that occurs in D.3. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

theorem changed_injective (p m q : ℕ) (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    Function.Injective (projected p m q ∘ₗ basisChange p m q) := by
  intro x y h
  apply chargedPowerActualProjection_injective p m q hp hm
  rw [← actual_projection, ← actual_projection]
  exact congrArg (read p m q) h

theorem basisChange_surjective (p m q : ℕ) (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    Function.Surjective (basisChange p m q) := by
  apply (injective_iff_surjective_of_finrank_eq_finrank
    (chargedLiteralExteriorTensorEquiv m (q+1)).finrank_eq).mp
  intro x y h
  apply changed_injective p m q hp hm
  exact congrArg (projected p m q) h

theorem projected_injective (p m q : ℕ) (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    Function.Injective (projected p m q) := by
  intro T U h
  obtain ⟨x,rfl⟩ := basisChange_surjective p m q hp hm T
  obtain ⟨y,rfl⟩ := basisChange_surjective p m q hp hm U
  exact congrArg (basisChange p m q) (changed_injective p m q hp hm h)

theorem read_kernel (p m q : ℕ) (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    read p m q '' (ker (S p (q+1) (p*q+m)) : Set _) =
      (range (chargedPowerActualLinear p m q) : Set _) := by
  rw [projected_kernel p m q hp]
  ext f
  constructor
  · rintro ⟨y,⟨T,rfl⟩,rfl⟩
    obtain ⟨x,rfl⟩ := basisChange_surjective p m q hp hm T
    exact ⟨x,(chargedPowerActualLinear_eq p m q x).trans (actual_projection p m q x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨basisChange p m q x,rfl⟩,
      (actual_projection p m q x).trans (chargedPowerActualLinear_eq p m q x).symm⟩

theorem projected_rank (p m q : ℕ) (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    Module.finrank ℂ (ker (S p (q+1) (p*q+m))) = Nat.choose (2*m+4) (q+1) := by
  rw [projected_kernel p m q hp,
    ← (LinearEquiv.ofInjective _ (projected_injective p m q hp hm)).finrank_eq,
    exterior_rank]

end
end FQHEResearch.StaticD02
