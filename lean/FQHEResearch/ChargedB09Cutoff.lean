import FQHEResearch.ChargedB09Pairing
import FQHEResearch.ChargedB09Singlet
import Mathlib.Data.Int.Cast.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! In the single-promotion sector the ordinary shell has three
vacancies. Its total degree is at most 16. A positive promoted index
can always be reduced unless the highest-weight vector is zero. -/

namespace FQHEResearch.ChargedB09

/-- The ten ordinary orbitals have total shift 15. The three holes
are represented by a strictly increasing triple. -/
def SingleWeight {K : Type*} [Zero K] (k L : ℕ) (x : ℕ → K) : Prop :=
  ∀ r, x r ≠ 0 → ∃ a b c i : ℕ, a < b ∧ b < c ∧ c < 10 ∧ i < 4+2*k ∧
    r = 1023 - 2^a - 2^b - 2^c + 2^(10+i) ∧
    15 + level k a + level k b + level k c + i + L =
      12 + orbit a + orbit b + orbit c + k

theorem index_positive {k L a b c i : ℕ} (hk : 4+L < k)
    (hab : a < b) (hbc : b < c) (hc : c < 10)
    (he : 15 + level k a + level k b + level k c + i + L =
      12 + orbit a + orbit b + orbit c + k) : 0 < i := by
  unfold level orbit at he
  split_ifs at he <;> omega

variable {K : Type*} [CommRing K]

def raised (x : ℕ → K) (q j : ℕ) :=
  if j != 3 && j != 9 && (q >>> j) % 4 == 1 then
    ((orbit j+1 : ℕ) : K) * x (q + 2^j) else 0

theorem trans_eq (x : ℕ → K) (k q : ℕ) :
    pairing x (trans k q) = ∑ j ∈ Finset.range (13+2*k), raised x q j := by
  unfold trans
  generalize 13+2*k = n
  induction n with
  | zero => simp [pairing]
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, pairing_append, ih, Finset.sum_range_succ]
    simp only [List.filterMap_cons, List.filterMap_nil, raised]
    split_ifs <;> simp [pairing, Nat.shiftLeft_eq]

theorem leading [NoZeroDivisors K] [CharZero K] {x : ℕ → K} {m n k : ℕ}
    (hh : ∀ q, pairing x (trans k q) = 0) (hm : m < 2^n)
    (hn : 10 ≤ n) (hk : n < 13+2*k)
    (hz : ∀ r < m + 2^(n+1), x r = 0) : x (m + 2^(n+1)) = 0 := by
  have hs := hh (m + 2^n)
  rw [trans_eq, Finset.sum_eq_single n] at hs
  · have he : (m + 2^n) >>> n = 1 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt hm]
    rw [raised, if_pos (by simp [he, show n ≠ 3 by omega, show n ≠ 9 by omega])] at hs
    rw [show m+2^n+2^n = m+2^(n+1) by rw [pow_succ]; omega] at hs
    exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast Nat.succ_ne_zero (orbit n))
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · have hl : 2^j < 2^n := Nat.pow_lt_pow_right (by decide) h
      have he := hz (m + 2^n + 2^j) (by rw [pow_succ]; omega)
      simp [raised, he]
    · have hl : 2^(n+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) h
      have he : (m + 2^n) >>> j = 0 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
        rw [pow_succ] at hl
        omega
      simp [raised, he]
  · simp [hk]

/-- The singlet case is L = 0. The same cutoff works at all spins. -/
theorem single_zero [NoZeroDivisors K] [CharZero K] {x : ℕ → K} {k L : ℕ}
    (hk : 4+L < k) (hw : SingleWeight k L x)
    (hh : ∀ q, pairing x (trans k q) = 0) : x = 0 := by
  funext r
  change x r = 0
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_contra hne
    obtain ⟨a,b,c,i,hab,hbc,hc,hi,hr,he⟩ := hw r hne
    have hp := index_positive hk hab hbc hc he
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    subst r
    have hl : 1024 ≤ 2^(10+t) := Nat.pow_le_pow_right (show 2 > 0 by decide) (Nat.le_add_right 10 t)
    have hm : 1023 - 2^a - 2^b - 2^c < 2^(10+t) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans
        ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))) hl
    exact hne (leading (n := 10+t) hh hm (by omega) (by omega) ih)

end FQHEResearch.ChargedB09
