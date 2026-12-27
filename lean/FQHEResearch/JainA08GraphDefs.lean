import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

/-! Paper I, §23. The row size n = 1 + 2h + r. A slot labels a connected
component of the zero-edge graph. The two copies of Row are ordered as
(a₀, x, c, u) and (b₀, b, d, v). The order within a row is immaterial. -/

open scoped BigOperators
namespace FQHEResearch.JainA08Graph

abbrev Slot (h r : ℕ) := Unit ⊕ Fin h ⊕ Fin r
abbrev Row (h r : ℕ) := Slot h r ⊕ Fin h
abbrev Vertex (h r : ℕ) := Row h r ⊕ Row h r

variable {h r : ℕ}

abbrev big : Slot h r := .inl ()
abbrev small (i : Fin h) : Slot h r := .inr (.inl i)
abbrev regular (j : Fin r) : Slot h r := .inr (.inr j)

def left : Row h r → Slot h r := Sum.elim id small
def right : Row h r → Slot h r := Sum.elim id (fun _ => big)
def slot : Vertex h r → Slot h r := Sum.elim left right

def isSmall : Slot h r → Bool
  | .inr (.inl _) => true
  | _ => false

/-- Both row labels belong to the same slot exactly on the zero edges. -/
def cross (a b : Row h r) : ℕ :=
  if left a = right b then 0 else
  if left a = big ∧ isSmall (right b) then 2 else 1

noncomputable def index (a : Row h r) := Fintype.equivFin (Row h r) a

/-- Same-row edges carry weight two. Orient each such edge once.
All cross edges use the sign convention A minus B. -/
noncomputable def wt : Vertex h r → Vertex h r → ℕ
  | .inl a, .inl b | .inr a, .inr b => if index a < index b then 2 else 0
  | .inl a, .inr b => cross a b
  | .inr _, .inl _ => 0

theorem card_slot : Fintype.card (Slot h r) = 1 + h + r := by
  simp [Slot, Fintype.card_sum, add_assoc]

theorem card_row : Fintype.card (Row h r) = 1 + 2*h + r := by
  rw [Fintype.card_sum, card_slot, Fintype.card_fin]
  omega

theorem card_vertex : Fintype.card (Vertex h r) = 2*(1 + 2*h + r) := by
  rw [Fintype.card_sum, card_row]
  omega

theorem same_wt (a b : Row h r) :
    (if index a < index b then 2 else 0) + (if index b < index a then 2 else 0) =
    if a = b then 0 else 2 := by
  by_cases e : a = b
  · subst b; simp
  have hne : index a ≠ index b := fun he => e ((Fintype.equivFin _).injective he)
  split_ifs <;> omega

theorem cross_zero (a b : Row h r) : cross a b = 0 ↔ left a = right b := by
  unfold cross
  split_ifs <;> simp_all

theorem cross_le (a b : Row h r) (ha : a ≠ .inl big) : cross a b ≤ 1 := by
  have hn : left a ≠ big := by
    rcases a with a | a
    · exact fun he => ha (congrArg Sum.inl he)
    · simp [left, small, big]
  unfold cross
  split_ifs <;> simp_all

end FQHEResearch.JainA08Graph
