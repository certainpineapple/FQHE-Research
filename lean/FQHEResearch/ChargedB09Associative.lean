import FQHEResearch.ChargedB09Parity
import FQHEResearch.ChargedB09Exterior

/-! Associativity of the signed exterior product on the three masks. -/

namespace FQHEResearch.ChargedB09

private theorem or_zero_iff (x y : ℕ) :
    x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨Nat.eq_zero_of_le_zero (Nat.left_le_or.trans_eq h),
      Nat.eq_zero_of_le_zero (Nat.right_le_or.trans_eq h)⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem join_left {a b c : ℕ} (h : a &&& b = 0) :
    (a+b) &&& c = 0 ↔ a &&& c = 0 ∧ b &&& c = 0 := by
  rw [← or_of_disjoint a b h,Nat.and_comm,Nat.and_or_distrib_left,or_zero_iff,Nat.and_comm c a,Nat.and_comm c b]

theorem join_right {a b c : ℕ} (h : b &&& c = 0) :
    a &&& (b+c) = 0 ↔ a &&& b = 0 ∧ a &&& c = 0 := by
  rw [← or_of_disjoint b c h,Nat.and_or_distrib_left,or_zero_iff]

variable {K : Type*} [CommRing K]

def twist (bit : Bool) (v : K) := if bit then -v else v

theorem cross_eq (x : ℕ → K) (a b : ℕ) :
    cross x a b =
      if a &&& b = 0 then twist (parityBit a b) (x (a+b)) else 0 := by
  rw [cross,zero_inversions]
  cases parityBit a b <;> simp [twist]

theorem cross_assoc (x : ℕ → K) (a b c : ℕ) :
    cross (fun i => cross x i c) a b = cross (cross x a) b c := by
  simp only [cross_eq]
  by_cases h : a &&& b = 0
  · simp only [if_pos h, join_left h]
    by_cases g : b &&& c = 0
    · simp only [if_pos g, join_right g]
      by_cases l : a &&& c = 0
      · rw [if_pos ⟨l,g⟩, if_pos ⟨h,l⟩]
        rw [← xor_of_disjoint a b h, ← xor_of_disjoint b c g, parity_left, parity_right,
          xor_of_disjoint a b h, xor_of_disjoint b c g, add_assoc]
        cases parityBit a b <;> cases parityBit a c <;> cases parityBit b c <;> simp [twist]
      · simp [l,twist]
    · simp [g,twist]
  · rw [if_neg h]
    by_cases g : b &&& c = 0
    · rw [if_pos g, if_neg (fun he => h ((join_right g).mp he).1)]
      simp [twist]
    · rw [if_neg g]

theorem cross_zero (x : ℕ → K) : cross x 0 = x := by
  funext i
  simp [cross_eq,twist,parityBit,prefixBits,above]

end FQHEResearch.ChargedB09
