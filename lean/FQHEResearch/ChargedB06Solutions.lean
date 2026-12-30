import FQHEResearch.ChargedB06Certificate

/-! Check the integral null vectors before applying any six-body row. -/

namespace FQHEResearch.ChargedB06

theorem run_at {test : ℕ → Bool} {n : ℕ} (h : run test 0 n = true) {i : ℕ} (hi : i < n) :
    test i = true :=
  run_iff.mp h i (Nat.zero_le i) (by simpa using hi)

private theorem eval_sub (a b : ℕ → ℂ) (r : Row) :
    eval (fun i => a i - b i) r = eval a r - eval b r := by
  induction r with
  | nil => simp [eval]
  | cons t r ih =>
    obtain ⟨j,c⟩ := t
    rw [eval, eval, eval, ih, mul_sub]
    ring

namespace Data

variable (d : Data)

noncomputable def vector (j i : ℕ) : ℂ :=
  (digit (d.plus i) j : ℂ) - (digit (d.minus i) j : ℂ)

noncomputable def solution (j : ℕ) := read d.cols (d.vector j)

def sample (k j : ℕ) : ℤ :=
  let i := d.cols.pos k
  if i < d.cols.size then
    ((d.pos i >>> (48*j)) % base : ℕ) - (((d.neg i >>> (48*j)) % base : ℕ) : ℤ)
  else 0

theorem solution_eq (j k : ℕ) : d.solution j k = (d.sample k j : ℂ) := by
  simp only [solution, read, sample, vector, plus, minus, digit, base,
    Nat.shiftRight_eq_div_pow, pow_mul]
  split <;> simp_all only [if_pos, Int.cast_sub, Int.cast_natCast, Int.cast_zero]

variable {d} (h : d.Verified)
include h

theorem Verified.digits (i j : ℕ) :
    digit (d.plus i) j ≤ 2147483647 ∧ digit (d.minus i) j ≤ 2147483647 := by
  by_cases hi : i < d.cols.size
  · have hh := Bool.and_eq_true_iff.mp (run_at h.bounds hi)
    rw [plus, minus, if_pos hi, if_pos hi]
    exact ⟨fits_bound (by decide) hh.1 _, fits_bound (by decide) hh.2 _⟩
  · simp [plus, minus, hi, digit]

theorem Verified.eval_zero {i : ℕ} (hi : i < d.rows.size) (j : ℕ) :
    eval (d.vector j) (d.row i) = 0 := by
  have hr := (Bool.and_eq_true_iff.mp (run_at h.equations hi)).1
  obtain ⟨ht,he⟩ := Bool.and_eq_true_iff.mp hr
  have hw : total (d.row i) * 2147483647 < base := by
    have hm : total (d.row i) < 65536 := of_decide_eq_true ht
    unfold base
    omega
  have hp := (digit_pack (fun a b => (h.digits a b).1) hw j).1
  have hn := (digit_pack (fun a b => (h.digits a b).2) hw j).1
  rw [show pack d.plus (d.row i) = pack d.minus (d.row i) from eq_of_beq he, hn] at hp
  unfold vector
  rw [eval_sub, ← pack_eval, ← pack_eval, hp, sub_self]

theorem Verified.solution_mem (j : ℕ) :
    d.solution j ∈ highest d.N d.f d.D := by
  have hc := Table.exact_of_check h.cols
  have hr := Table.exact_of_check h.rows
  refine ⟨fun k hk => hc.outside _ hk, fun b hb => ?_⟩
  rw [solution, translation_read, ← (hr.right b hb).2]
  exact h.eval_zero (hr.right b hb).1 j

end Data
end FQHEResearch.ChargedB06
