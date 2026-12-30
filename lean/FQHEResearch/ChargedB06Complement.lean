import FQHEResearch.ChargedB06Counts
import FQHEResearch.ChargedB03Sum

/-! A rotation-invariant subspace splits off orthogonally. The
highest-weight multiplicities are additive in this splitting. -/

open Module
namespace FQHEResearch.ChargedB06
open JainA02PhysicalHilbert JainA02FluxOperators JainA02FluxEigen
open JainA02UnitaryHighestSpan JainA09Invariant

variable {n M : ℕ} {U V : Submodule ℂ (H n M)}

theorem split_space (hv : V ≤ U) : U = V ⊔ (U ⊓ Vᗮ) := by
  refine le_antisymm ?_ (sup_le hv inf_le_left)
  intro x hx
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  obtain ⟨y,hy,z,hz,h⟩ := Submodule.exists_add_mem_mem_orthogonal V x
  have hu : z ∈ U := by
    rw [h] at hx
    exact (U.add_mem_iff_right (hv hy)).mp hx
  exact Submodule.mem_sup.mpr ⟨y,hy,z,⟨hu,hz⟩,h.symm⟩

theorem split_dimension (hv : V ≤ U) :
    finrank ℂ U = finrank ℂ V + finrank ℂ (U ⊓ Vᗮ : Submodule ℂ (H n M)) := by
  exact (congrArg (fun W : Submodule ℂ (H n M) => finrank ℂ W) (split_space hv)).trans
    (SingleHole.add_orth inf_le_right)

private theorem split_zero {T : H n M →ₗ[ℂ] H n M} {x y : H n M}
    (h : Stable T V) (ho : Stable T Vᗮ) (hx : x ∈ V) (hy : y ∈ Vᗮ)
    (hz : T (x+y) = 0) : T x = 0 ∧ T y = 0 := by
  rw [map_add] at hz
  have he : T x = 0 := by
    have ht : T x ∈ Vᗮ := by rw [eq_neg_of_add_eq_zero_left hz]; exact Vᗮ.neg_mem (ho y hy)
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ht _ (h x hx))
  exact ⟨he,by simpa [he] using hz⟩

theorem split_peaks (hv : V ≤ U) (hi : Invariant Finset.univ V) (d : ℕ) :
    peaks U d = peaks V d ⊔ peaks (U ⊓ Vᗮ) d := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_right _ hv) (inf_le_inf_right _ inf_le_left))
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp ((split_space hv).le hx.1)
  let T := transport (zFlux (M:=M) (N:=n) Finset.univ) -
    weightAt (N:=n) M Finset.univ d • LinearMap.id
  have hs {W : Submodule ℂ (H n M)} (hw : Invariant Finset.univ W) : Stable T W :=
    fun u hu => W.sub_mem (hw.height _ hu) (W.smul_mem _ hu)
  obtain ⟨a,b⟩ := split_zero hi.raise hi.orth.raise hy hz.2 hx.2.1
  obtain ⟨c,e⟩ := split_zero (hs hi) (hs hi.orth) hy hz.2 hx.2.2
  exact Submodule.mem_sup.mpr ⟨y,⟨hy,a,c⟩,z,⟨hz,b,e⟩,rfl⟩

theorem split_spins (hv : V ≤ U) (hi : Invariant Finset.univ V) (l : ℕ) :
    multiplicity U l = multiplicity V l + multiplicity (U ⊓ Vᗮ) l := by
  unfold multiplicity
  rw [split_peaks hv hi]
  apply SingleHole.add_orth
  intro x hx
  exact (Submodule.mem_orthogonal _ _).mpr fun y hy =>
    (Submodule.mem_orthogonal _ _).mp hx.1.2 y hy.1

end FQHEResearch.ChargedB06
