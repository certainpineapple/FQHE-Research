import FQHEResearch.ChargedB06Batch

/-! A bit at address r certifies the presence of the electronic
occupation mask r. No order of elimination is prescribed. -/

namespace FQHEResearch.ChargedB09.Electronic
open ChargedB06

def word (l : List ℕ) := (l.map (fun i => 2^i)).sum

def masks : ℕ → ℕ → ℕ → ℕ
  | 0 => fun n d => if n == 0 && d == 0 then 1 else 0
  | m+1 =>
    let atIndex := indexed fun n => indexed (masks m n)
    fun n d => atIndex n d |||
      (if 0 < n && m ≤ d then atIndex (n-1) (d-m) <<< (1 <<< m) else 0)

theorem contains (m : ℕ) (l : List ℕ) (hl : l.Pairwise (· > ·))
    (hm : ∀ i ∈ l, i < m) :
    (masks m l.length l.sum).testBit (word l) = true := by
  induction m generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons a t => exact (Nat.not_lt_zero _ (hm a List.mem_cons_self)).elim
  | succ m ih =>
    simp only [masks,indexed_eq, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : ∀ i ∈ l, i < m
    · exact Or.inl (ih l hl h)
    right
    cases l with
    | nil => simp at h
    | cons a t =>
      obtain ⟨ha,ht⟩ := List.pairwise_cons.mp hl
      have h₁ : a < m+1 := hm a List.mem_cons_self
      have h₂ : a = m := by
        by_contra hn
        apply h
        intro i hi
        rcases List.mem_cons.mp hi with rfl|hi
        · omega
        · have := ha i hi; omega
      subst a
      have he := ih t ht (fun i hi => ha i hi)
      rw [if_pos (by simp), show 1 <<< m = 2^m by simp [Nat.shiftLeft_eq],
        Nat.testBit_shiftLeft]
      simpa [word] using he

def seen (t : Table) : ℕ → ℕ
  | 0 => 0
  | n+1 => seen t n ||| (if t.pos (t.key n) == n then 1 <<< (t.key n) else 0)

theorem seen_sound {t : Table} {n r : ℕ} (h : (seen t n).testBit r = true) :
    t.pos r < n ∧ t.key (t.pos r) = r := by
  induction n with
  | zero => simp [seen] at h
  | succ n ih =>
    rw [seen,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨ha,hb⟩ := ih h
      exact ⟨by omega,hb⟩
    split at h
    · next he =>
      have hh : t.key n = r := by simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm] using h
      rw [← hh, eq_of_beq he]
      exact ⟨by omega,rfl⟩
    · simp at h

end FQHEResearch.ChargedB09.Electronic
