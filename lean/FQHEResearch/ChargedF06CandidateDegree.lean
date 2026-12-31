import FQHEResearch.ChargedF06CandidateEval
import FQHEResearch.JainA02AlgebraicZeroUpper

/-! The P.24 witness respects the original per-particle flux cap.
The two seed blocks have disjoint variable sets. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA02PhysicalDelta JainA02AlgebraicZeroUpper

theorem degree_rename_out {α β : Type*} [DecidableEq β]
    (f : α → β) (g : MvPolynomial α ℂ) (i : β) (hi : i ∉ Set.range f) :
    degreeOf i (rename f g) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro d hd
  have hn : i ∉ (rename f g).vars := by
    intro h
    obtain ⟨j,_,hj⟩ := mem_vars_rename f g h
    exact hi ⟨j,hj⟩
  exact le_of_eq (mem_support_not_mem_vars_zero hd hn)

theorem seed_degree (l : ℕ) (i : Fin (l+3)) : degreeOf i (seed l) ≤ 2*l := by
  have hr : Function.Injective (Fin.natAdd (l+1) : Fin 2 → Fin ((l+1)+2)) := by
    intro a b h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change (l+1)+a.val = (l+1)+b.val at hh
    omega
  have hl (j : Fin (l+1)) : Fin.castAdd 2 j ∉ Set.range (Fin.natAdd (l+1)) := by
    rintro ⟨v,hv⟩
    have hh := congrArg Fin.val hv
    change (l+1)+v.val = j.val at hh
    have := j.isLt
    omega
  have hh (j : Fin 2) : Fin.natAdd (l+1) j ∉ Set.range (Fin.castAdd 2) := by
    rintro ⟨v,hv⟩
    have h := congrArg Fin.val hv
    change v.val = (l+1)+j.val at h
    have := v.isLt
    omega
  refine @Fin.addCases (l+1) 2 (fun j => degreeOf j (seed l) ≤ 2*l) ?_ ?_ i
  · intro j
    unfold seed
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degree_rename_out _ _ _ (hl j),add_zero,
      degreeOf_rename_of_injective (Fin.castAdd_injective (l+1) 2)]
    exact (degreeOf_pow_le _ _ _).trans (by rw [Delta_coordinate_degree])
  · intro j
    unfold seed
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degree_rename_out _ _ _ (hh j),zero_add,degreeOf_rename_of_injective hr]
    exact (degreeOf_pow_le _ _ _).trans (by rw [Delta_coordinate_degree]; omega)

theorem symSeed_degree (l : ℕ) (i : Fin (l+3)) : degreeOf i (symSeed l) ≤ 2*l := by
  unfold symSeed
  refine (degreeOf_sum_le _ _ _).trans ?_
  apply Finset.sup_le
  intro σ _
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [degreeOf_rename_of_injective σ.injective]
  exact seed_degree l j

theorem omega_degree (l p : ℕ) (i : Fin (l+3)) :
    degreeOf i (omega l p) ≤ (p-1)*(l+2)+2*l := by
  unfold omega
  refine (degreeOf_mul_le _ _ _).trans (Nat.add_le_add ?_ (symSeed_degree l i))
  exact (degreeOf_pow_le _ _ _).trans (by rw [Delta_coordinate_degree])

end FQHEResearch.OrderJump
