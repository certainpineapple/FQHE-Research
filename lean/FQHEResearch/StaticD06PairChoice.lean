import FQHEResearch.StaticD06Normalize
import FQHEResearch.StaticD06Build

/-! The two single contacts and their sum on one normalized cell. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

inductive Choice where
  | first | second | both

def Choice.eval : Choice → ℝ → ℝ → ℝ
  | .first, a, _ => a
  | .second, _, b => b
  | .both, a, b => a+b

def Choice.target (w : Choice) (p j k : ℕ) (z : ℂ) := match w with
  | .first => pairMinimum p j z
  | .second => pairMinimum p k z
  | .both => productMinimum p j k z

def Choice.cost (w : Choice) (p j k : ℕ) (z : Cell) :=
  w.eval (flat p j k z) (flat p k j (reverseCell z))

theorem Choice.lower (w : Choice) (p j k : ℕ) (z : Cell) :
    w.target p j k (z low low) ≤ w.cost p j k z := by
  have h : reduced (reverseCell z) = transpose (reduced z) := funext fun i =>
    funext fun a => reduced_reverse z a i
  cases w
  · exact (side_bound p j k (reduced z)).trans (side_le_flat p j k z)
  · exact (side_bound p k j (reduced (reverseCell z))).trans (side_le_flat p k j (reverseCell z))
  · have hb := add_le_add (side_le_flat p j k z) (side_le_flat p k j (reverseCell z))
    rw [h] at hb
    exact (sides_bound p j k (reduced z)).trans hb

theorem Choice.attain (w : Choice) (p j k : ℕ) (z : ℂ) :
    ∃ v : Cell, v low low = z ∧ w.cost p j k v = w.target p j k z := by
  cases w
  · obtain ⟨x,hx,h⟩ := side_min p j k z
    refine ⟨encode x,hx,?_⟩
    exact (flat_encode p j k x).trans h
  · obtain ⟨x,hx,h⟩ := side_min p k j z
    refine ⟨reverseCell (encode x),hx,?_⟩
    exact (flat_encode p k j x).trans h
  · obtain ⟨x,hx,h⟩ := sides_min p j k z
    refine ⟨encode x,hx,?_⟩
    rw [Choice.cost,Choice.eval,flat_encode,reverse_encode,flat_encode]
    exact h

theorem root_swap (M j k : ℕ) (t : I) : root M (t,j,k) = root M (t,k,j) := by
  unfold root rawWeight count
  dsimp
  rw [Nat.add_comm j k]
  have hs := weight_order (right t) (M-(k+j)) j k
  rw [order_right] at hs
  exact congrArg (fun a : ℕ => Real.sqrt a) hs.symm

theorem cell_opposite (t : I) (M q r : ℕ) (F : Wave 4) :
    readCell (right t) M r q F = reverseCell (readCell (left t) M q r F) :=
  funext fun c => funext fun b => cell_other (left t) M q r F b c

end
end FQHEResearch.StaticD06
