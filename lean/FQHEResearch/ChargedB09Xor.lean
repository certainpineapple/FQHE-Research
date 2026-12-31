import FQHEResearch.ChargedB09Rows

/-! Parity arithmetic on the three binary occupation masks. -/

namespace FQHEResearch.ChargedB09

theorem xor_of_disjoint (a b : ℕ) (h : a &&& b = 0) : a ^^^ b = a + b := by
  suffices ∀ n a b : ℕ, a+b < n → a &&& b = 0 → a ^^^ b = a+b from
    this _ a b (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b hl he
    by_cases hz : a+b = 0
    · simp [show a = 0 by omega, show b = 0 by omega]
    have hd : a/2 &&& b/2 = 0 := by
      rw [← Nat.and_div_two, he]
    have hr := ih (a/2) (b/2) (by omega) hd
    have hq := Nat.xor_div_two (a:=a) (b:=b)
    rw [hr] at hq
    have hb := Nat.xor_mod_two_eq_one (a:=a) (b:=b)
    have hi := congrArg (fun t => t.testBit 0) he
    simp [Nat.testBit_to_div_mod] at hi
    omega

private theorem split_bits {a b n : ℕ} (ha : a < 2^n) :
    a + (b <<< n) = a ^^^ (b <<< n) := by
  symm
  apply xor_of_disjoint
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · simp [Nat.testBit_shiftLeft, Nat.not_le.mpr hi]
  have hu : a.testBit i = false :=
    Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [hu]

private def stageBit (j x : ℕ) := x ^^^ (x >>> j)

private theorem stage_xor (i x y : ℕ) :
    stageBit i (x ^^^ y) = stageBit i x ^^^ stageBit i y := by
  rw [stageBit,stageBit,stageBit,Nat.shiftRight_xor_distrib]
  ac_rfl

theorem above_xor (x y : ℕ) : above (x ^^^ y) = above x ^^^ above y := by
  let f z := stageBit 32 (stageBit 16 (stageBit 8 (stageBit 4 (stageBit 2 (stageBit 1 z)))))
  change f (x ^^^ y) >>> 1 = (f x >>> 1) ^^^ (f y >>> 1)
  simp only [f, stage_xor,Nat.shiftRight_xor_distrib]

def prefixBits (a : ℕ) :=
  (above (a % 256) % 256) + ((above ((a >>> 8) % 256) % 256) <<< 8) +
    (above (a >>> 16) <<< 16)

theorem prefix_xor (a b : ℕ) : prefixBits (a ^^^ b) = prefixBits a ^^^ prefixBits b := by
  have h8 (x : ℕ) : x % 256 < 2^8 := Nat.mod_lt _ (by decide)
  have h16 (x y : ℕ) : x % 256 + ((y % 256) <<< 8) < 2^16 := by
    rw [Nat.shiftLeft_eq]; omega
  have hm (x y : ℕ) : (x ^^^ y) % 256 = x % 256 ^^^ y % 256 :=
    Nat.xor_mod_two_pow (n:=8)
  unfold prefixBits
  rw [split_bits (h16 _ _), split_bits (h16 _ _), split_bits (h16 _ _)]
  simp only [split_bits (h8 _)]
  simp only [hm,Nat.shiftRight_xor_distrib,above_xor,Nat.shiftLeft_xor_distrib]
  simp only [Nat.xor_assoc]
  ac_rfl

theorem or_of_disjoint (a b : ℕ) (h : a &&& b = 0) : a ||| b = a+b := by
  rw [← xor_of_disjoint a b h]
  apply Nat.eq_of_testBit_eq
  intro i
  have ht := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_and,Nat.zero_testBit] at ht
  rw [Nat.testBit_or,Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

end FQHEResearch.ChargedB09
