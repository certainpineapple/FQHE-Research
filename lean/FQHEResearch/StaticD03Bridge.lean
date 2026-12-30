import FQHEResearch.StaticD03Polar
import FQHEResearch.StaticD01Physical

/-! Coordinate change for the five-particle D.1 variational principle.
The exterior coordinates may include imaginary parts of all free amplitudes. -/

namespace FQHEResearch.StaticD03.Block
open FQHEResearch.StaticD01 Filter Topology Set
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {p N : ℕ}
  (A : Block ι) (B : Block κ) (E : Exterior (ι → κ → ℝ))

/-- A parametrization of the full LLL fiber, with internal and remaining
channels evaluated on the same lift. -/
structure Coordinates (x : lowest p 5 N) where
  decode : (ι → κ → ℝ) → E.free N → States p 5 N
  feasible : ∀ y ∈ allowed A B, ∀ z, overlap p 5 N (decode y z) = overlap p 5 N x
  complete : ∀ v : States p 5 N, overlap p 5 N v = overlap p 5 N x →
    ∃ y ∈ allowed A B, ∃ z, decode y z = v
  split : ∀ y ∈ allowed A B, ∀ z,
    sphereEnergy p (table p 5 N (decode y z)) =
      internal A B (1/N) y + E.residual N y z

theorem schur_polar (hN : 0 < N) {x : lowest p 5 N}
    (C : Coordinates A B E x) :
    energy (S p 5 N) x / (A.normSq (1/N) * B.normSq (1/N)) = polar A B E N := by
  have h := physical_minimum hN x
  unfold polar full minimum
  congr 1
  symm
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨v,hv,he⟩ := h.1
    obtain ⟨y,hy,z,rfl⟩ := C.complete v hv
    exact ⟨(y,z), ⟨hy,trivial⟩, (C.split y hy z).symm.trans he⟩
  · rintro _ ⟨⟨y,z⟩,hy,rfl⟩
    exact h.2 ⟨C.decode y z, C.feasible y hy.1 z, C.split y hy.1 z⟩

end
end FQHEResearch.StaticD03.Block