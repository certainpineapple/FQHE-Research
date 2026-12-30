import FQHEResearch.ChargedB06Mask
import FQHEResearch.ChargedB06Sparse
import Mathlib.Data.ZMod.Basic

/-! Reduction modulo 199 is used only to certify a nonzero minor.
The null vectors will be checked separately in characteristic zero. -/

namespace FQHEResearch.ChargedB06

abbrev F := ZMod 199

def multiple (n v : ℕ) : Bool :=
  v % 199 == 0 && fits n 4294967295 (v / 199)

theorem multiple_digit {n v : ℕ} (h : multiple n v = true) (i : ℕ) :
    (digit v i : F) = 0 := by
  obtain ⟨hd,hb⟩ := Bool.and_eq_true_iff.mp h
  have he : 199 * (v/199) = v := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (eq_of_beq hd))
  have hc (j : ℕ) : 199 * digit (v/199) j < base := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 199 (fits_bound (by decide) hb j)) (by decide)
  have ha := digit_scale hc i
  rw [he] at ha
  rw [ha, Nat.cast_mul, ZMod.natCast_self, zero_mul]

def entry (r : Row) (i : ℕ) : ℕ := pack (fun j => if j=i then 1 else 0) r

def checkRelation (n : ℕ) (u : ℕ → ℕ) (r s : Row) : Bool :=
  total r < 65536 && total s < 65536 &&
    multiple n (pack unitWord r + pack u s)

theorem relation {n : ℕ} {u : ℕ → ℕ} {r s : Row}
    (hu : ∀ j i, digit (u j) i ≤ 255)
    (h : checkRelation n u r s = true) (i : ℕ) :
    (entry r i : F) + eval (fun j => (digit (u j) i : F)) s = 0 := by
  simp only [checkRelation, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr,hs⟩,hm⟩ := h
  have hw (j k : ℕ) : digit (unitWord j) k ≤ 1 := by
    rw [digit_unit]; split <;> decide
  have hp (k : ℕ) := digit_pack hw (r := r) (by unfold base; omega) k
  have hq (k : ℕ) := digit_pack hu (r := s) (by unfold base; omega) k
  have ha (k : ℕ) : digit (pack unitWord r) k + digit (pack u s) k < base := by
    apply lt_of_le_of_lt (Nat.add_le_add (hp k).2 (hq k).2)
    unfold base; omega
  have hz := multiple_digit hm i
  rw [digit_add ha, digit_row (by unfold base; omega), (hq i).1, Nat.cast_add,
    pack_eval (K := F) (fun j => digit (u j) i)] at hz
  exact hz

def checkPivot (n i u : ℕ) : Bool :=
  fits n 255 u && u % unitWord i == 0 && ((u >>> (48*i)) % base) % 199 != 0

theorem pivot {n i u : ℕ} (h : checkPivot n i u = true) :
    (∀ j, digit u j ≤ 255) ∧ (∀ j < i, digit u j = 0) ∧ (digit u i : F) ≠ 0 := by
  simp only [checkPivot, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, unitWord_eq] at h
  obtain ⟨⟨hb,hz⟩,hn⟩ := h
  refine ⟨fits_bound (by decide) hb, ?_, ?_⟩
  · intro j hj
    rw [digit, ← Nat.mod_mul_right_div_self, ← pow_succ]
    have hd : base^(j+1) ∣ u := (pow_dvd_pow base hj).trans (Nat.dvd_of_mod_eq_zero hz)
    rw [Nat.mod_eq_zero_of_dvd hd, Nat.zero_div]
  · rw [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
    intro hd
    apply hn
    rw [Nat.shiftRight_eq_div_pow, pow_mul]
    exact Nat.mod_eq_zero_of_dvd hd

end FQHEResearch.ChargedB06
