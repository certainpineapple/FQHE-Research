import FQHEResearch.ChargedB09Blade
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Disjoint labelled triples and permutations of the two Vandermonde
copies and the selected row list. No readout equality is assumed. -/

namespace FQHEResearch.ChargedB09
open Equiv Equiv.Perm

/-- The three bit fields are disjoint, regardless of the row label. -/
theorem slot_test (a b c i : ℕ) (ha : a < 8) (hb : b < 8) :
    (slotBits a b c).testBit i = decide (i = a ∨ i = 8+b ∨ i = 16+c) := by
  have h₁ : a ≠ 8+b := by omega
  have h₂ : a ≠ 16+c := by omega
  have h₃ : 8+b ≠ 16+c := by omega
  simp only [slotBits,Nat.shiftLeft_eq,one_mul,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : a = i
  · subst i
    simp [h₁,h₂,Ne.symm h₁,Ne.symm h₂]
  · by_cases g : 8+b = i
    · subst i
      simp [h,h₃,Ne.symm h,Ne.symm h₃]
    · by_cases k : 16+c = i
      · subst i
        simp [h,g,Ne.symm h,Ne.symm g]
      · simp [h,g,k,Ne.symm h,Ne.symm g,Ne.symm k]

theorem slots_disjoint_iff {a b c d e f : ℕ}
    (ha : a < 8) (hb : b < 8) (hd : d < 8) (he : e < 8) :
    slotBits a b c &&& slotBits d e f = 0 ↔ a ≠ d ∧ b ≠ e ∧ c ≠ f := by
  constructor
  · intro h
    have ht (i : ℕ) := congrArg (fun x : ℕ => x.testBit i) h
    refine ⟨?_,?_,?_⟩
    · intro h₁
      subst d
      simpa [Nat.testBit_and,slot_test _ _ _ _ ha hb,slot_test _ _ _ _ ha he] using ht a
    · intro h₁
      subst e
      simpa [Nat.testBit_and,slot_test _ _ _ _ ha hb,slot_test _ _ _ _ hd hb] using ht (8+b)
    · intro h₁
      subst f
      simpa [Nat.testBit_and,slot_test _ _ _ _ ha hb,slot_test _ _ _ _ hd he] using ht (16+c)
  · rintro ⟨h₁,h₂,h₃⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,slot_test _ _ _ _ ha hb,slot_test _ _ _ _ hd he]
    by_cases hx : i = a ∨ i = 8+b ∨ i = 16+c
    · have hy : ¬ (i = d ∨ i = 8+e ∨ i = 16+f) := by
        intro hy
        rcases hx with h|h|h <;> rcases hy with g|g|g <;> omega
      simp [hx,hy]
    · simp [hx]

/-- Label a triple by the actual index of the chosen row, so a valid
assignment has no arbitrary source-row or electronic-index choices. -/
abbrev TripleAssignment := (Fin 8 → Fin 8) × (Fin 8 → Fin 8) × (Fin 8 → Fin 8)

def tripleMask (R : Fin 8 → ℕ) (u : TripleAssignment) (i : Fin 8) : ℕ :=
  slotBits (u.1 i).val (u.2.1 i).val (R (u.2.2 i))

def DisjointAssignment (R : Fin 8 → ℕ) (u : TripleAssignment) : Prop :=
  ∀ i j : Fin 8, i ≠ j → tripleMask R u i &&& tripleMask R u j = 0

theorem disjoint_assignment_iff {R : Fin 8 → ℕ} (hR : Function.Injective R)
    (u : TripleAssignment) :
    DisjointAssignment R u ↔ Function.Injective u.1 ∧
      Function.Injective u.2.1 ∧ Function.Injective u.2.2 := by
  constructor
  · intro h
    have hh (i j : Fin 8) (hne : i ≠ j) :
        (u.1 i).val ≠ (u.1 j).val ∧ (u.2.1 i).val ≠ (u.2.1 j).val ∧
          R (u.2.2 i) ≠ R (u.2.2 j) :=
      (slots_disjoint_iff (u.1 i).isLt (u.2.1 i).isLt
        (u.1 j).isLt (u.2.1 j).isLt).mp (h i j hne)
    refine ⟨?_,?_,?_⟩
    · intro i j he
      by_contra hn
      exact (hh i j hn).1 (congrArg Fin.val he)
    · intro i j he
      by_contra hn
      exact (hh i j hn).2.1 (congrArg Fin.val he)
    · intro i j he
      by_contra hn
      exact (hh i j hn).2.2 (congrArg R he)
  · rintro ⟨h₁,h₂,h₃⟩ i j hne
    exact (slots_disjoint_iff (u.1 i).isLt (u.2.1 i).isLt
      (u.1 j).isLt (u.2.1 j).isLt).mpr
      ⟨fun h => hne (h₁ (Fin.ext h)),fun h => hne (h₂ (Fin.ext h)),
        fun h => hne (h₃ (hR h))⟩

abbrev ThreePerm := Equiv.Perm (Fin 8) × Equiv.Perm (Fin 8) × Equiv.Perm (Fin 8)

def permAssignments (v : ThreePerm) : TripleAssignment :=
  (v.1,v.2.1,v.2.2)

/-- Exact one-to-one correspondence; no multiplicity or order factor. -/
noncomputable def assignmentEquiv (R : Fin 8 → ℕ) (hR : Function.Injective R) :
    ThreePerm ≃ {u : TripleAssignment // DisjointAssignment R u} where
  toFun v := ⟨permAssignments v,(disjoint_assignment_iff hR _).mpr
    ⟨v.1.injective,v.2.1.injective,v.2.2.injective⟩⟩
  invFun u :=
    let h := (disjoint_assignment_iff hR u.val).mp u.property
    (Equiv.ofBijective u.val.1 (Finite.injective_iff_bijective.mp h.1),
      Equiv.ofBijective u.val.2.1 (Finite.injective_iff_bijective.mp h.2.1),
      Equiv.ofBijective u.val.2.2 (Finite.injective_iff_bijective.mp h.2.2))
  left_inv v := by
    apply Prod.ext
    · apply Equiv.ext; intro i; rfl
    · apply Prod.ext <;> apply Equiv.ext <;> intro i <;> rfl
  right_inv u := by
    apply Subtype.ext
    exact rfl

/-- Exact pairwise sign decomposition at legal row ids. The full product
over all site pairs can now be compared with the three permutation signs. -/
theorem triple_pair_sign {K : Type*} [CommRing K]
    {R : Fin 8 → ℕ} (hR : StrictMono R) (hbound : ∀ i, R i < 22)
    (v : ThreePerm) (i j : Fin 8) :
    signBit (K:=K) (parityBit (tripleMask R (permAssignments v) i)
      (tripleMask R (permAssignments v) j)) =
      signBit (decide (v.1 j < v.1 i)) *
      signBit (decide (v.2.1 j < v.2.1 i)) *
      signBit (decide (v.2.2 j < v.2.2 i)) := by
  change signBit (K:=K)
      (parityBit (slotBits (v.1 i).val (v.2.1 i).val (R (v.2.2 i)))
        (slotBits (v.1 j).val (v.2.1 j).val (R (v.2.2 j)))) = _
  rw [parity_slots (v.1 i).isLt (v.2.1 i).isLt (hbound _) (v.1 j).isLt
    (v.2.1 j).isLt (hbound _), signBit_xor, signBit_xor]
  have he : (R (v.2.2 j) < R (v.2.2 i)) ↔ v.2.2 j < v.2.2 i :=
    hR.lt_iff_lt
  simp only [Fin.lt_iff_val_lt_val] at he ⊢
  by_cases h : R (v.2.2 j) < R (v.2.2 i)
  · simp [h, he.mp h]
  · have h' : ¬ (v.2.2 j).val < (v.2.2 i).val := fun h1 => h (he.mpr h1)
    simp [h,h']

/-- The last four physical indices are reversed in the sparse fold:
4↔7 and 5↔6. Both transpositions are essential. -/
def tailReverse : Equiv.Perm (Fin 8) :=
  (Equiv.swap (4 : Fin 8) 7).trans (Equiv.swap (5 : Fin 8) 6)

theorem tailReverse_sign : Equiv.Perm.sign tailReverse = 1 := by
  rw [tailReverse,sign_trans,sign_swap (by decide : (4 : Fin 8) ≠ 7),
    sign_swap (by decide : (5 : Fin 8) ≠ 6)]
  norm_num

theorem tailReverse_apply (i : Fin 8) :
    (tailReverse i).val = if i.val < 4 then i.val else 11-i.val := by
  fin_cases i <;> decide +kernel

theorem tailReindex_sign (π : Equiv.Perm (Fin 8)) :
    Equiv.Perm.sign (tailReverse.trans π) = Equiv.Perm.sign π := by
  rw [sign_trans,tailReverse_sign]
  simp

end FQHEResearch.ChargedB09
