import FQHEResearch.ChargedB06Radial
import FQHEResearch.ChargedB06Partitions

/-! Paper I, Eqs. (14)–(15). Each pair of centers contributes six,
a center and a singleton two, and a singleton pair two. The second
grouping accounts for the remaining small-degree obstructions. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06.Radial
open JainA02GroupingShiftBridge JainA02Eq15Product JainA02FiveShiftFactors
open JainA02MaximalGrouping

variable {k s : ℕ}

def first (k s : ℕ) :=
  Fintype.card (CenterEdge k) * 6 + (k*s)*2 + Fintype.card (CenterEdge s)*2

def second (s : ℕ) (g : Fin k → Fin k) := ∑ e : GroupEdge k s, groupPower g e

theorem height_first (hne : Eq14GroupedFactor k s ≠ 0) :
    height (Eq14GroupedFactor k s) = first k s := by
  apply height_of_scale hne
  unfold Eq14GroupedFactor
  rw [map_mul, map_mul scale]
  rw [scale_prod (fun e : CenterEdge k => (Sum.inl e.val.2 : Fin k ⊕ Fin s))
    (fun e => Sum.inl e.val.1) (fun _ => 6)]
  rw [scale_prod (fun e : Fin k × Fin s => (Sum.inl e.1 : Fin k ⊕ Fin s))
    (fun e => Sum.inr e.2) (fun _ => 2)]
  rw [scale_prod (fun e : CenterEdge s => (Sum.inr e.val.2 : Fin k ⊕ Fin s))
    (fun e => Sum.inr e.val.1) (fun _ => 2)]
  simp only [first, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, pow_add, map_mul]
  ring

theorem height_second (g : Fin k → Fin k) (hne : Eq15Factor (s := s) g ≠ 0) :
    height (Eq15Factor (s := s) g) = second s g := by
  apply height_of_scale hne
  exact scale_prod (fun e => (endpoints e).2) (fun e => (endpoints e).1) (groupPower g)

/-- Only a handful of genuine grouping cases need checking at n ≤ 8.
No list of allowed groupings is supplied. The functions g range over
all endomaps of the set of centers. -/
theorem degree_floor (g : Fin k → Fin k) (h : 2*k+s ≤ 8) :
    lower (2*k+s) ≤ first k s + second s g := by
  have hk : k ≤ 4 := by omega
  have hs : s ≤ 8 := by omega
  interval_cases k <;> interval_cases s <;>
    first
    | omega
    | exact le_trans (by decide) (Nat.le_add_right _ _)
    | revert g; decide +kernel

end FQHEResearch.ChargedB06.Radial
