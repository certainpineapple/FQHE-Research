import FQHEResearch.ChargedB06Partitions

/-! A kernel-checked reindexing. Every generated label must round trip
and the bit set of returned addresses must be exactly the full interval. -/

namespace FQHEResearch.ChargedB06

structure Table where
  size : ℕ
  key : ℕ → ℕ
  addr : ℕ → ℕ

def Table.pos (t : Table) (k : ℕ) : ℕ :=
  if t.key (t.addr k) == k then t.addr k else t.size

def Table.check (t : Table) (N f D loss : ℕ) : Bool :=
  mask N f D loss (fun k => 1 <<< t.pos k) == (1 <<< t.size) - 1

structure Table.Exact (t : Table) (s : Set ℕ) : Prop where
  mem : ∀ i < t.size, t.key i ∈ s
  left : ∀ i < t.size, t.pos (t.key i) = i
  right : ∀ k ∈ s, t.pos k < t.size ∧ t.key (t.pos k) = k

theorem Table.exact_of_check {t : Table} {N f D loss : ℕ} (h : t.check N f D loss = true) :
    t.Exact (labels N f D loss) := by
  have hb (i : ℕ) : i < t.size ↔ ∃ k ∈ labels N f D loss, t.pos k = i := by
    have he := bit_mask N f D loss i (fun k => 1 <<< t.pos k)
    rw [show mask N f D loss (fun k => 1 <<< t.pos k) = _ from eq_of_beq h] at he
    simpa only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow,
      decide_eq_true_eq] using he
  have hr (k : ℕ) (hk : k ∈ labels N f D loss) : t.pos k < t.size ∧ t.key (t.pos k) = k := by
    have hl := (hb (t.pos k)).mpr ⟨k,hk,rfl⟩
    refine ⟨hl, ?_⟩
    unfold pos at hl ⊢
    by_cases he : t.key (t.addr k) = k
    · simp [he]
    · simp [he] at hl
  have hl (i : ℕ) (hi : i < t.size) : t.key i ∈ labels N f D loss ∧ t.pos (t.key i) = i := by
    obtain ⟨k,hk,rfl⟩ := (hb i).mp hi
    rw [(hr k hk).2]
    exact ⟨hk,rfl⟩
  exact ⟨fun i hi => (hl i hi).1, fun i hi => (hl i hi).2, hr⟩

/-- Constant-time slices of the packed label and displacement tables. -/
def atBits (w v i : ℕ) := (v >>> (w * i)) % (1 <<< w)

def tabulate (n labels a b shifts positions : ℕ) : Table where
  size := n
  key := atBits 48 labels
  addr k := atBits 16 positions ((k + atBits 16 shifts (k % a)) % b)

end FQHEResearch.ChargedB06
