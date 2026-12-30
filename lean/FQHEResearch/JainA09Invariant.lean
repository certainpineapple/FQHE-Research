import FQHEResearch.JainA09Ladder

/-! Paper I, §26. The part of an arbitrary coefficient test that
survives the full angular momentum action on a cluster. -/

namespace FQHEResearch.JainA09Invariant
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02UnitaryHighestSpan
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA01HighestProjection

variable {N M : ℕ} {S : Finset (Fin (N+1))} {U V : Submodule ℂ (H N M)}

structure Invariant (S : Finset (Fin (N+1))) (U : Submodule ℂ (H N M)) : Prop where
  raise : Stable (transport (raiseFlux S)) U
  lower : Stable (transport (lowerFlux S)) U
  height : Stable (transport (zFlux S)) U

theorem Invariant.inf (h : Invariant S U) (g : Invariant S V) : Invariant S (U ⊓ V) :=
  ⟨stable_inf _ _ _ h.raise g.raise,stable_inf _ _ _ h.lower g.lower,
    stable_inf _ _ _ h.height g.height⟩

private theorem stable_sum {A : H N M →ₗ[ℂ] H N M} (h : Stable A U) (g : Stable A V) :
    Stable A (U ⊔ V) := by
  intro x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
  exact Submodule.mem_sup.mpr ⟨_,h _ hu,_,g _ hv,(map_add _ _ _).symm⟩

theorem Invariant.sup (h : Invariant S U) (g : Invariant S V) : Invariant S (U ⊔ V) :=
  ⟨stable_sum h.raise g.raise,stable_sum h.lower g.lower,stable_sum h.height g.height⟩

theorem Invariant.orth (h : Invariant S U) : Invariant S Uᗮ := by
  obtain ⟨r,l,z⟩ := orthogonal_stable _ _ _ U h.raise h.lower h.height
    (transport_raise_adjoint S) (transport_lower_adjoint S) (transport_z_adjoint S)
  exact ⟨r,l,z⟩

theorem invariant_high {o : Fin (N+1)} (ho : o ∈ S) (c : ℕ) :
    Invariant S (highRelativeSpan (M:=M) S c) := by
  rw [← relative_equals_highest_sectors S o ho]
  obtain ⟨r,l,z⟩ := relativeH_stable (M:=M) S o ho c
  exact ⟨r,l,z⟩

noncomputable def core (S : Finset (Fin (N+1))) (U : Submodule ℂ (H N M)) :
    Submodule ℂ (H N M) where
  carrier := {x | ∃ V : Submodule ℂ (H N M), Invariant S V ∧ V ≤ U ∧ x ∈ V}
  zero_mem' := by
    have hb (A : H N M →ₗ[ℂ] H N M) : Stable A ⊥ := by
      intro x hx
      change x = 0 at hx
      simp [hx]
    exact ⟨⊥,⟨hb _,hb _,hb _⟩,bot_le,Submodule.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨V,hV,hv,hx⟩ ⟨W,hW,hw,hy⟩
    exact ⟨V ⊔ W,hV.sup hW,sup_le hv hw,Submodule.mem_sup.mpr ⟨x,hx,y,hy,rfl⟩⟩
  smul_mem' := by
    rintro a x ⟨V,hV,hv,hx⟩
    exact ⟨V,hV,hv,V.smul_mem a hx⟩

theorem core_le (S : Finset (Fin (N+1))) (U : Submodule ℂ (H N M)) : core S U ≤ U := by
  rintro x ⟨_,_,h,hx⟩
  exact h hx

theorem le_core (h : Invariant S V) (hle : V ≤ U) : V ≤ core S U :=
  fun _ hx => ⟨V,h,hle,hx⟩

theorem core_invariant (S : Finset (Fin (N+1))) (U : Submodule ℂ (H N M)) :
    Invariant S (core S U) := by
  constructor <;> rintro x ⟨V,hV,hle,hx⟩
  · exact ⟨V,hV,hle,hV.raise x hx⟩
  · exact ⟨V,hV,hle,hV.lower x hx⟩
  · exact ⟨V,hV,hle,hV.height x hx⟩

end FQHEResearch.JainA09Invariant
