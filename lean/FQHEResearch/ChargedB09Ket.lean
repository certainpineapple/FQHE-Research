import FQHEResearch.ChargedB09Cutoff
import FQHEResearch.ChargedB09Dual

/-! Highest-weight witnesses are sparse integer combinations of
configurations. Lowering a row into a repeated orbital contributes zero. -/

namespace FQHEResearch.ChargedB09

def down (k r : ℕ) : List Term :=
  (List.range (13+2*k)).filterMap fun j =>
    if j != 3 && j != 9 && (r >>> j) % 4 == 2 then
      some (r - (1 <<< j), ((orbit j+1 : ℕ) : ℤ))
    else none

def lower (k : ℕ) (v : List Term) :=
  v.flatMap fun t => scale t.2 (down k t.1)

variable {K : Type*} [CommRing K]

def delta (q r : ℕ) : K := if r == q then 1 else 0

def ket (K : Type*) [CommRing K] (v : List Term) (r : ℕ) : K :=
  pairing (delta r) v

def lowered (x : ℕ → K) (r j : ℕ) :=
  if j != 3 && j != 9 && (r >>> j) % 4 == 2 then
    ((orbit j+1 : ℕ) : K) * x (r - 2^j) else 0

theorem down_eq (x : ℕ → K) (k r : ℕ) :
    pairing x (down k r) = ∑ j ∈ Finset.range (13+2*k), lowered x r j := by
  unfold down
  generalize 13+2*k = n
  induction n with
  | zero => simp [pairing]
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, pairing_append, ih, Finset.sum_range_succ]
    simp only [List.filterMap_cons, List.filterMap_nil, lowered]
    split_ifs <;> simp [pairing, Nat.shiftLeft_eq]

theorem bit_step (q r j : ℕ) :
    ((q >>> j) % 4 = 1 ∧ q + 2^j = r) ↔
    ((r >>> j) % 4 = 2 ∧ r - 2^j = q) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hp := Nat.two_pow_pos j
  constructor
  · rintro ⟨h,rfl⟩
    rw [Nat.add_div_right _ hp, Nat.add_sub_cancel]
    omega
  · rintro ⟨h,he⟩
    have hl : 2^j ≤ r := by
      by_contra! hh
      rw [Nat.div_eq_of_lt hh] at h
      contradiction
    have hr : q + 2^j = r := by rw [← he, Nat.sub_add_cancel hl]
    rw [← hr, Nat.add_div_right _ hp] at h
    omega

theorem transpose_step (q r j : ℕ) :
    raised (delta (K := K) r) q j = lowered (delta q) r j := by
  have hh := bit_step q r j
  simp only [raised, lowered, delta, Bool.and_eq_true, beq_iff_eq]
  split_ifs <;> simp_all

theorem transpose (q r k : ℕ) :
    pairing (delta (K := K) r) (trans k q) = pairing (delta q) (down k r) := by
  rw [trans_eq, down_eq]
  exact Finset.sum_congr rfl fun j _ => transpose_step q r j

end FQHEResearch.ChargedB09
