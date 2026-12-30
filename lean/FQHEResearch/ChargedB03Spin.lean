import FQHEResearch.ChargedB03Peaks

/-! Stability and irreducibility of one physical multiplet,
including the two endpoint formulas of the ladder. -/

namespace FQHEResearch.SingleHole
open Exciton JainA02PhysicalHilbert JainA02FluxBasis JainA02FluxOperators
open JainA02LadderAlgebra JainA02UnitaryHighestSpan JainA09Invariant JainA09Pole

variable {q M J : ℕ} {x : H q M} {V : Submodule ℂ (H q M)}

theorem level_mem (x : H q M) {i : ℕ} (hi : i ≤ J) : level x i ∈ branch J x :=
  Submodule.subset_span ⟨⟨i,by omega⟩,rfl⟩

theorem branch_le (h : Stable (down q M) V) (hx : x ∈ V) : branch J x ≤ V := by
  rw [branch,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact descent_mem _ _ h _ hx _

theorem branch_stable (A : H q M →ₗ[ℂ] H q M)
    (h : ∀ i ≤ J, A (level x i) ∈ branch J x) : Stable A (branch J x) := by
  suffices branch J x ≤ (branch J x).comap A from fun _ hv => this hv
  rw [branch,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact h i.val (by omega)

theorem Peak.invariant (hx : Peak J x) :
    Invariant Finset.univ (branch J x) := by
  constructor
  · apply branch_stable (up q M)
    intro i hi
    cases i with
    | zero =>
      change up q M x ∈ _
      rw [hx.high]
      exact Submodule.zero_mem _
    | succ i =>
      rw [level,descend_raise _ _ _ (lie q M) x _ hx.high hx.weight]
      exact Submodule.smul_mem _ _ (level_mem x (by omega))
  · apply branch_stable (down q M)
    intro i hi
    rw [← level_next]
    rcases eq_or_lt_of_le hi with rfl | h
    · rw [hx.endpoints.1]
      exact Submodule.zero_mem _
    exact level_mem x h
  · apply branch_stable (twiceZ q M)
    intro i hi
    rw [level,descend_weight _ _ _ (lie q M) x _ hx.weight]
    exact Submodule.smul_mem _ _ (level_mem x hi)

theorem Peak.highest_line (hx : Peak J x) {y : H q M} (hy : y ∈ branch J x)
    (hr : up q M y = 0) : ∃ a : ℂ, y = a • x := by
  let a := @inner ℂ _ _ x y / @inner ℂ _ _ x x
  let z := y - a • x
  have hz : z ∈ branch J x :=
    Submodule.sub_mem _ hy (Submodule.smul_mem _ _ (level_mem x (Nat.zero_le J)))
  have h0 : up q M z = 0 := by simp [z,hr,hx.high]
  have ho : z ∈ (branch J x)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨i,hi⟩,rfl⟩ := hv
      change @inner ℂ _ _ (level x i) z = 0
      cases i with
      | zero =>
        change @inner ℂ _ _ x (y - a • x) = 0
        have hn := (inner_self_ne_zero (𝕜:=ℂ)).mpr hx.ne
        unfold a
        rw [inner_sub_right,inner_smul_right,div_mul_cancel₀ _ hn,sub_self]
      | succ i =>
        rw [level_next,down,← transport_raise_adjoint,show transport (raiseFlux Finset.univ) z = 0 from h0,inner_zero_right]
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left,hu,hv,add_zero]
    | smul b v _ ih => rw [inner_smul_left,ih,mul_zero]
  exact ⟨a,sub_eq_zero.mp (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp ho _ hz))⟩

theorem Peak.irreducible (hx : Peak J x) (h : V ≤ branch J x)
    (hV : Invariant Finset.univ V) : V = ⊥ ∨ V = branch J x := by
  by_cases hm : x ∈ V
  · exact Or.inr (le_antisymm h (branch_le hV.lower hm))
  left
  apply eq_bot_iff.mpr
  apply invariant_induction hV
  intro f m hf hv hr _ r
  have h0 : up q M (physicalEquiv _ _ f) = 0 := by rw [up,transport_apply,hr,map_zero]
  obtain ⟨a,ha⟩ := hx.highest_line (h hv) h0
  have hn : a ≠ 0 := by
    intro he
    rw [he,zero_smul,map_eq_zero_iff _ (physicalEquiv q M).injective] at ha
    exact hf ha
  rw [ha] at hv
  exact False.elim (hm ((Submodule.smul_mem_iff _ hn).mp hv))

end FQHEResearch.SingleHole
