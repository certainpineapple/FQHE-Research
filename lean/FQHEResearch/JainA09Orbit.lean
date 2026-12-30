import FQHEResearch.JainA09Rotations
import FQHEResearch.JainA09Axes
import FQHEResearch.JainA09Rule

/-! Paper I, §26. Equivalence between every group rotation and
the exact invariant kernel used in the angular-momentum proof. -/

namespace FQHEResearch.JainA09Orbit
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA09Invariant
open FQHEResearch.JainA09Pole
open FQHEResearch.JainA09Rule
open FQHEResearch.JainA09Axes
open FQHEResearch.JainA09Flows
open FQHEResearch.JainA09Rotations

variable {N M : ℕ} (S : Finset (Fin (N+1))) (U : Submodule ℂ (H N M))

abbrev GroupAt (M : ℕ) := ↥(rotations (axes S M))

noncomputable def act (g : GroupAt S M) : H N M →L[ℂ] H N M := g.val.val

theorem act_continuous : Continuous (act (M:=M) S) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem invariant_iff : Invariant S U ↔ ∀ g : GroupAt S M, Preserves U (act S g) := by
  rw [← axes_iff]
  exact (rotation_iff (axes_skew S) U).symm

noncomputable def orbitKernel : Submodule ℂ (H N M) where
  carrier := {x | ∀ g : GroupAt S M, act S g x ∈ U}
  zero_mem' g := by rw [map_zero]; exact U.zero_mem
  add_mem' hx hy g := by rw [map_add]; exact U.add_mem (hx g) (hy g)
  smul_mem' a _ hx g := by rw [map_smul]; exact U.smul_mem a (hx g)

theorem orbit_kernel_eq : orbitKernel S U = core S U := by
  apply le_antisymm
  · apply le_core
    · rw [invariant_iff]
      intro g x hx u
      exact hx (u*g)
    · intro x hx
      exact hx 1
  · intro x hx g
    exact core_le S U (((invariant_iff S _).mp (core_invariant S U) g) x hx)

theorem rotated_pole_iff (t : ℕ) (x : H N M) :
    (∀ g : GroupAt S M, pole S t (act S g x) ∈ U) ↔ x ∈ accepted S t U := by
  rw [accepted,← orbit_kernel_eq]
  rfl

end FQHEResearch.JainA09Orbit
