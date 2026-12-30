import FQHEResearch.StaticD02Parent

/-! D.4 in the same Hilbert space and contact Hamiltonian as D.1–D.3. -/

namespace FQHEResearch.StaticD02
open StaticD01 LinearMap
noncomputable section

variable {n m q p : ℕ}

def atFlux {M : ℕ} (h : flux q m p = M) :
    Exterior m (q+1) →ₗ[ℂ] States p (q+1) M :=
  h ▸ lifted p q m

def parent (p m q : ℕ) := atFlux (flux_eq q m p)

def projected (p m q : ℕ) :=
  (lowest p (q+1) (p*q+m)).orthogonalProjection.toLinearMap ∘ₗ parent p m q

theorem parent_wave (p : ℕ) (T : Exterior m (q+1)) :
    wave _ _ (table _ _ _ (parent p m q T)) =
      delta (q := q) u v ^ p * wave _ _ T.val := by
  suffices ∀ (M : ℕ) (h : flux q m p = M),
      wave _ _ (table _ _ _ (atFlux h T)) =
        delta (q := q) u v ^ p * wave _ _ T.val from this _ (flux_eq q m p)
  intro M h
  subst M
  rw [show atFlux (rfl : flux q m p = _) = lifted p q m from rfl,
    table_lifted, multiply_wave]

theorem parent_injective (p m q : ℕ) : Function.Injective (parent p m q) := by
  suffices ∀ (M : ℕ) (h : flux q m p = M), Function.Injective (atFlux h) from
    this _ (flux_eq q m p)
  intro M h
  subst M
  exact lifted_injective _ _ _

theorem parent_kernel (p m q : ℕ) (hp : 1 ≤ p) :
    ker (H p (q+1) (p*q+m)) = range (parent p m q) := by
  suffices ∀ (M : ℕ) (h : flux q m p = M), ker (H p (q+1) M) = range (atFlux h) from
    this _ (flux_eq q m p)
  intro M h
  subst M
  exact lifted_kernel p q m hp

/-- The full two-level CF image, with no injectivity restriction. -/
theorem projected_kernel (p m q : ℕ) (hp : 1 ≤ p) :
    ker (S p (q+1) (p*q+m)) = range (projected p m q) := by
  let L := (lowest p (q+1) (p*q+m)).orthogonalProjection.toLinearMap
  exact (schur_kernel _ (parent_positive _ _ _)).trans
    ((congrArg (Submodule.map L) (parent_kernel p m q hp)).trans
      (range_comp (parent p m q) L).symm)

theorem exterior_rank (m n : ℕ) :
    Module.finrank ℂ (Exterior m n) = Nat.choose (2*m+4) n := by
  rw [← (chargedLiteralExteriorTensorEquiv m n).finrank_eq, chargedLiteralExterior_finrank]
  congr 1

theorem parent_rank (p m q : ℕ) (hp : 1 ≤ p) :
    Module.finrank ℂ (ker (H p (q+1) (p*q+m))) = Nat.choose (2*m+4) (q+1) := by
  rw [parent_kernel p m q hp, ← (LinearEquiv.ofInjective _ (parent_injective p m q)).finrank_eq,
    exterior_rank]

end
end FQHEResearch.StaticD02
