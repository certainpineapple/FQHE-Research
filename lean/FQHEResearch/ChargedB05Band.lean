import FQHEResearch.ChargedB05Family
import FQHEResearch.JainA09Pole

namespace FQHEResearch.Exciton
open JainA02PhysicalHilbert JainA02FluxOperators JainA02LadderAlgebra
open JainA02UnitaryHighestSpan JainA09Invariant JainA02AngularProjector JainA02CasimirSector

variable {p m q J : ℕ} {x : H q (p*q+m)}

noncomputable def band (p m J : ℕ) (x : H q (p*q+m)) :=
  Submodule.span ℂ (Set.range (ladder (p:=p) (m:=m) (J:=J) x))

theorem band_mem (x : H q (p*q+m)) (i : ℕ) (hi : i ≤ J) :
    descent (down q (p*q+m)) i x ∈ band p m J x :=
  Submodule.subset_span ⟨⟨i,by omega⟩,rfl⟩

theorem band_le {V : Submodule ℂ (H q (p*q+m))} (h : Stable (down q (p*q+m)) V)
    (hx : x ∈ V) : band p m J x ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact descent_mem _ _ h _ hx _

theorem Peak.band_dimension (hx : Peak p m J x) :
    Module.finrank ℂ (band p m J x) = J+1 := by
  have h : LinearIndependent ℂ (ladder (p:=p) (m:=m) (J:=J) x) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hx.terminates.2 hx.orthogonal
  rw [band,finrank_span_eq_card h,Fintype.card_fin]

theorem Peak.band_casimir (hx : Peak p m J x) (v) (hv : v ∈ band p m J x) :
    angularCasimir Finset.univ v = ((J:ℂ)*(J+2)) • v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact hx.casimir i
  | zero => rw [map_zero,smul_zero]
  | add u v _ _ hu hv => rw [map_add,hu,hv,smul_add]
  | smul a v _ hv => rw [map_smul,hv,smul_comm a]

private theorem stable_of_levels (A : H q (p*q+m) →ₗ[ℂ] H q (p*q+m))
    (h : ∀ i ≤ J, A (descent (down q (p*q+m)) i x) ∈ band p m J x) :
    Stable A (band p m J x) := by
  suffices band p m J x ≤ (band p m J x).comap A from fun _ hv=>this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h i.val (by omega)

theorem Peak.band_invariant (hx : Peak p m J x) :
    Invariant Finset.univ (band p m J x) := by
  constructor
  · apply stable_of_levels (up q (p*q+m))
    intro i hi
    cases i with
    | zero => rw [descent,hx.raise]; exact Submodule.zero_mem _
    | succ i =>
      rw [descend_raise _ _ _ (lie _ _) x _ hx.raise hx.weight]
      exact Submodule.smul_mem _ _ (band_mem x i (by omega))
  · apply stable_of_levels (down q (p*q+m))
    intro i hi
    change descent _ (i+1) _ ∈ _
    rcases hi.eq_or_lt with rfl | h
    · rw [hx.terminates.1]
      exact Submodule.zero_mem _
    exact band_mem x _ h
  · apply stable_of_levels (twiceZ q (p*q+m))
    intro i hi
    rw [descend_weight _ _ _ (lie _ _) x _ hx.weight]
    exact Submodule.smul_mem _ _ (band_mem x i hi)

end FQHEResearch.Exciton
