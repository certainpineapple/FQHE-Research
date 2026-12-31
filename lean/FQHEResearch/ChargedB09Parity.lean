import FQHEResearch.ChargedB09Xor

/-! The inversion bit is a bilinear form over binary masks. Its
restriction to singleton bits is checked on the full orbital range. -/

namespace FQHEResearch.ChargedB09

def parityBit (a b : ℕ) : Bool :=
  let x := prefixBits a &&& b
  (x ^^^ above x).testBit 0

theorem zero_inversions (a b : ℕ) : (inversions a b == 0) = !parityBit a b := by
  let x := prefixBits a &&& b
  change ((x ^^^ above x) % 2 == 0) = !(x ^^^ above x).testBit 0
  generalize x ^^^ above x = y
  rw [Bool.eq_iff_iff]
  simp [Nat.testBit_to_div_mod]

private theorem interchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem parity_left (x y z : ℕ) :
    parityBit (x ^^^ y) z = (parityBit x z ^^ parityBit y z) := by
  simp only [parityBit,prefix_xor,Nat.and_xor_distrib_right,above_xor,Nat.testBit_xor]
  exact interchange _ _ _ _

theorem parity_right (x y z : ℕ) :
    parityBit x (y ^^^ z) = (parityBit x y ^^ parityBit x z) := by
  simp only [parityBit,Nat.and_xor_distrib_left,above_xor,Nat.testBit_xor]
  exact interchange _ _ _ _

def fieldId (i : ℕ) := if i < 8 then 0 else if i < 16 then 1 else 2

set_option maxHeartbeats 4000000 in
theorem parity_single {i j : ℕ} (hi : i < 38) (hj : j < 38) :
    parityBit (1 <<< i) (1 <<< j) = (fieldId i == fieldId j && j < i) := by
  have h : (List.range 38).all (fun r => (List.range 38).all (fun s =>
      parityBit (1 <<< r) (1 <<< s) == (fieldId r == fieldId s && s < r))) = true := by
    decide +kernel
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    j (List.mem_range.mpr hj))

def slotBits (u v r : ℕ) := (1 <<< u) ^^^ (1 <<< (8+v)) ^^^ (1 <<< (16+r))

theorem parity_slots {a b c d e f : ℕ}
    (ha : a < 8) (hb : b < 8) (hc : c < 22) (hd : d < 8) (he : e < 8) (hf : f < 22) :
    parityBit (slotBits a b c) (slotBits d e f) =
      (decide (d < a) ^^ decide (e < b) ^^ decide (f < c)) := by
  simp only [slotBits,parity_left,parity_right]
  have h₁ : ∀ i < 38, ∀ j < 38, parityBit (1 <<< i) (1 <<< j) =
      (fieldId i == fieldId j && j < i) := fun _ hi _ hj => parity_single hi hj
  simp (disch := omega) only [h₁,fieldId,if_pos,if_neg, Nat.add_lt_add_iff_left]
  simp

end FQHEResearch.ChargedB09
