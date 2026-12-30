import FQHEResearch.ChargedB05Sector
import FQHEResearch.JainA09Pole

/-! Angular multiplets in the actual spherical Hilbert space.
The integer J is twice the spin. -/

namespace FQHEResearch.SingleHole
open Exciton JainA02PhysicalHilbert JainA02FluxBasis JainA02FluxOperators
open JainA02FluxDeficit JainA02FluxEigen JainA02LadderAlgebra

variable {q M J K : ℕ} {x y : H q M}

structure Peak (J : ℕ) (x : H q M) : Prop where
  ne : x ≠ 0
  high : up q M x = 0
  weight : twiceZ q M x = (J:ℂ) • x

noncomputable def level (x : H q M) (i : ℕ) := descent (down q M) i x

noncomputable def branch (J : ℕ) (x : H q M) : Submodule ℂ (H q M) :=
  Submodule.span ℂ (Set.range (fun i : Fin (J+1) => level x i.val))

theorem level_next (x : H q M) (r : ℕ) : level x (r+1) = down q M (level x r) := rfl

theorem Peak.endpoints (hx : Peak J x) :
    level x (J+1) = 0 ∧ ∀ i ≤ J, level x i ≠ 0 := by
  classical
  have hz : ∃ i, level x i = 0 := by
    obtain ⟨f,rfl⟩ := (physicalEquiv q M).surjective x
    refine ⟨(Finset.univ : Finset (Fin (q+1))).card*M+1,?_⟩
    rw [level,down,transported_descent,actual_lowering_nilpotent,map_zero]
  have hp : Nat.find hz ≠ 0 := by
    intro h
    have he := Nat.find_spec hz
    rw [h] at he
    exact hx.ne he
  let j := Nat.find hz - 1
  have he : j+1 = Nat.find hz := by unfold j; omega
  have hend : level x (j+1) = 0 := he.symm ▸ Nat.find_spec hz
  have hn (i) (hi : i ≤ j) : level x i ≠ 0 :=
    fun h => by have := Nat.find_min' hz h; omega
  have hJ : J = j := by
    exact_mod_cast first_zero_highest_integer _ _ _ (lie q M) x _ hx.high hx.weight
      j (hn j le_rfl) hend
  rw [hJ]
  exact ⟨hend,hn⟩

theorem Peak.orthogonal (hx : Peak J x) (hy : Peak K y) (i j : ℕ)
    (h : J ≠ K ∨ i ≠ j) : @inner ℂ _ _ (level x i) (level y j) = 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      have he := transport_z_adjoint Finset.univ x y
      change @inner ℂ _ _ x (twiceZ q M y) = @inner ℂ _ _ (twiceZ q M x) y at he
      rw [hx.weight,hy.weight,inner_smul_left,inner_smul_right,map_natCast] at he
      have hn : (K:ℂ) ≠ (J:ℂ) := by exact_mod_cast (h.resolve_right (not_not.mpr rfl)).symm
      exact (mul_eq_zero.mp (show ((K:ℂ)-J) * @inner ℂ _ _ x y = 0 by
        rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hn)
    | succ j =>
      change @inner ℂ _ _ x (transport (lowerFlux Finset.univ) (level y j)) = 0
      rw [transport_lower_adjoint,show transport (raiseFlux Finset.univ) x = 0 from hx.high,inner_zero_left]
  | succ i ih =>
    rw [level_next,down,← transport_raise_adjoint]
    cases j with
    | zero => change @inner ℂ _ _ _ (up q M y) = 0; rw [hy.high,inner_zero_right]
    | succ j =>
      have he := descend_raise _ _ _ (lie q M) y _ hy.high hy.weight j
      change @inner ℂ _ _ _ (up q M (descent (down q M) (j+1) y)) = 0
      rw [he,inner_smul_right]
      exact mul_eq_zero_of_right _ (ih j (by omega))

theorem Peak.dimension (hx : Peak J x) : Module.finrank ℂ (branch J x) = J+1 := by
  have h : LinearIndependent ℂ (fun i : Fin (J+1) => level x i.val) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero
      (fun i => hx.endpoints.2 i.val (by omega))
      (fun i j hij => hx.orthogonal hx _ _ (Or.inr (fun he => hij (Fin.ext he))))
  rw [branch,finrank_span_eq_card h,Fintype.card_fin]

end FQHEResearch.SingleHole
