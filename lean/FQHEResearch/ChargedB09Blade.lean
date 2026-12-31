import FQHEResearch.ChargedB09Associative

/-! Evaluating an ordered product of singleton masks on a linear
functional. Repetitions give zero, and the coefficient of a disjoint
product is determined by the inversion signs. -/

namespace FQHEResearch.ChargedB09

variable {K : Type*} [CommRing K]

def blade : List ℕ → (ℕ → K) → K
  | [], x => x 0
  | a :: l, x => blade l (cross x a)

def Clean : List ℕ → Prop
  | [] => True
  | a :: l => (∀ b ∈ l, a &&& b = 0) ∧ Clean l

def signBit (p : Bool) : K := if p then -1 else 1

def flips : List ℕ → K
  | [] => 1
  | a :: l => (l.map (fun b => signBit (parityBit a b))).prod * flips l

theorem clean_head (a : ℕ) (l : List ℕ) (hl : Clean l) :
    a &&& l.sum = 0 ↔ ∀ b ∈ l, a &&& b = 0 := by
  induction l generalizing a with
  | nil => simp
  | cons b t ih =>
    rw [Clean] at hl
    have hd : b &&& t.sum = 0 := by
      exact (ih b hl.2).mpr hl.1
    rw [List.sum_cons, join_right hd, ih a hl.2]
    simp

theorem signBit_xor (u v : Bool) :
    signBit (K:=K) (u ^^ v) = signBit u * signBit v := by
  cases u <;> cases v <;> simp [signBit]

theorem flips_head (a : ℕ) (l : List ℕ) (hl : Clean l) :
    signBit (K:=K) (parityBit a l.sum) =
      (l.map (fun b => signBit (parityBit a b))).prod := by
  induction l with
  | nil => simp [signBit,parityBit,above]
  | cons b t ih =>
    rw [Clean] at hl
    rw [List.sum_cons, ← xor_of_disjoint b t.sum ((clean_head b t hl.2).mpr hl.1),
      parity_right, signBit_xor, ih hl.2, List.map_cons, List.prod_cons]

theorem blade_clean (l : List ℕ) (hl : Clean l) (x : ℕ → K) :
    blade l x = flips l * x l.sum := by
  induction l generalizing x with
  | nil => simp [blade,flips]
  | cons a l ih =>
    rw [Clean] at hl
    rw [blade, ih hl.2, cross_eq, if_pos ((clean_head _ _ hl.2).mpr hl.1),
      flips, ← flips_head _ _ hl.2, List.sum_cons]
    cases parityBit a l.sum <;> simp [signBit,twist,mul_assoc]

theorem blade_dirty (l : List ℕ) (hl : ¬ Clean l) (x : ℕ → K) :
    blade l x = 0 := by
  induction l generalizing x with
  | nil => exact (hl trivial).elim
  | cons a l ih =>
    rw [blade]
    by_cases h : Clean l
    · rw [blade_clean l h,cross_eq,if_neg,mul_zero]
      exact fun he => hl ⟨(clean_head a l h).mp he,h⟩
    · exact ih h _

theorem cross_push (x : ℕ → K) (i j : ℕ) (b : List ℕ) :
    cross (fun t => blade b (cross x t)) i j = blade b (cross (cross x i) j) := by
  by_cases h : Clean b
  · simp only [blade_clean b h,← cross_assoc x i j b.sum]
    rw [cross_eq, cross_eq (fun t => cross x t b.sum)]
    split <;> simp [twist,mul_ite]
  · simp [blade_dirty b h,cross_eq,twist]

theorem blade_append (a b : List ℕ) (x : ℕ → K) :
    blade (a ++ b) x = blade a (fun i => blade b (cross x i)) := by
  induction a generalizing x with
  | nil => simp [blade,cross_zero]
  | cons i l ih =>
    rw [List.cons_append,blade,blade,ih]
    exact congrArg (blade l) (funext fun j => (cross_push x i j b).symm)

end FQHEResearch.ChargedB09
