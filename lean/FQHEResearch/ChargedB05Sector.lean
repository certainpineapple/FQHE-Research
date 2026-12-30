import FQHEResearch.ChargedB05Rotation
import FQHEResearch.JainA02FluxEigen

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows JainA02FluxOperators JainA02FluxBasis JainA02PhysicalHilbert
open JainA02FluxEigen JainA02LadderAlgebra JainA02UnitaryHighestSpan
open SingleQP hiding Row

variable {q M p m : ℕ}

noncomputable abbrev up (q M : ℕ) : H q M →ₗ[ℂ] H q M := transport (raiseFlux Finset.univ)
noncomputable abbrev down (q M : ℕ) : H q M →ₗ[ℂ] H q M := transport (lowerFlux Finset.univ)
noncomputable abbrev twiceZ (q M : ℕ) : H q M →ₗ[ℂ] H q M := transport (zFlux Finset.univ)

theorem lie (q M : ℕ) : LieLadder (up q M) (down q M) (twiceZ q M) :=
  transport_lie _ _ _ (actual_flux_lie _)

/-- Forget the physical normalization while retaining all amplitudes. -/
noncomputable def polynomial (q M : ℕ) : H q M →ₗ[ℂ] P q :=
  (FluxSpace q M).subtype.comp (physicalEquiv q M).symm.toLinearMap

@[simp] theorem polynomial_eq (f : FluxSpace q M) :
    polynomial q M (physicalEquiv q M f) = f.val := by simp [polynomial]

theorem polynomial_injective (q M : ℕ) : Function.Injective (polynomial q M) :=
  Subtype.val_injective.comp (physicalEquiv q M).symm.injective

theorem polynomial_up (v : H q M) :
    polynomial q M (up q M v) = raiseLinear Finset.univ (polynomial q M v) := by
  obtain ⟨f,rfl⟩ := (physicalEquiv q M).surjective v
  rw [up,transport_apply,polynomial_eq,polynomial_eq]
  rfl

theorem polynomial_down (v : H q M) :
    polynomial q M (down q M v) = lowerLinear M Finset.univ (polynomial q M v) := by
  obtain ⟨f,rfl⟩ := (physicalEquiv q M).surjective v
  rw [down,transport_apply,polynomial_eq,polynomial_eq]
  rfl

theorem polynomial_twiceZ (v : H q M) :
    polynomial q M (twiceZ q M v) = zLinear M Finset.univ (polynomial q M v) := by
  obtain ⟨f,rfl⟩ := (physicalEquiv q M).surjective v
  rw [twiceZ,transport_apply,polynomial_eq,polynomial_eq]
  rfl

noncomputable def sector (p m q : ℕ) : Submodule ℂ (H q (p*q+m)) :=
  (ordinary p m q).comap (polynomial q (p*q+m))

noncomputable def admitted (p m q : ℕ) : Submodule ℂ (H q (p*q+m)) :=
  (U q p).comap (polynomial q (p*q+m))

theorem physical_stable (W : Submodule ℂ (P q))
    (hW : ∀ u, W ≤ W.comap (electron u M)) :
    let V := W.comap (polynomial q M)
    Stable (up q M) V ∧ Stable (down q M) V ∧ Stable (twiceZ q M) V := by
  let V := W.comap (polynomial q M)
  have hr : Stable (up q M) V := by
    intro v hv
    unfold V
    rw [Submodule.mem_comap,polynomial_up,←electron_up M]
    exact hW .up hv
  have hl : Stable (down q M) V := by
    intro v hv
    unfold V
    rw [Submodule.mem_comap,polynomial_down,←electron_down M]
    exact hW .down hv
  refine ⟨hr,hl,?_⟩
  intro v hv
  rw [←(lie q M).RL]
  exact V.sub_mem (hr _ (hl v hv)) (hl _ (hr v hv))

theorem sector_orthogonal (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    let V := (sector p m q)ᗮ
    Stable (up q (p*q+m)) V ∧ Stable (down q (p*q+m)) V ∧ Stable (twiceZ q (p*q+m)) V := by
  have h := physical_stable _ (ordinary_axis hp hm)
  exact orthogonal_stable _ _ _ _ h.1 h.2.1 h.2.2
    (transport_raise_adjoint _) (transport_lower_adjoint _) (transport_z_adjoint _)

end FQHEResearch.Exciton
