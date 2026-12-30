import FQHEResearch.LaughlinE03Compose

/-! Opposite normalizations for the two Sylvester families. The first
polynomial has leading coefficient one, the second constant term one. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]

structure Full (d : ℕ) (U : Polynomial R) : Prop where
  deg : U.natDegree ≤ d
  lead : U.coeff d = 1

def syl (d : ℕ) (U V : Polynomial R) (i : ℕ) : Polynomial R :=
  if i < d then X^i * V else X^(i-d) * U

def res (n d : ℕ) (U V : Polynomial R) := (rows n (syl d U V)).det

variable {d i n e : ℕ} {U V : Polynomial R}

theorem syl_left (h : i < d) : syl d U V i = X^i * V := if_pos h

theorem syl_right (h : d ≤ i) : syl d U V i = X^(i-d) * U := if_neg (not_lt.mpr h)

theorem syl_add (d i : ℕ) (U V : Polynomial R) : syl d U V (d+i) = X^i * U := by
  rw [syl_right (by omega), Nat.add_sub_cancel_left]

theorem Full.high (h : Full d U) (hi : d ≤ i) : (X^(i-d) * U).natDegree ≤ i := by
  exact (deg_shift _ h.deg).trans (by omega)

theorem Full.one (h : Full d U) (hi : d ≤ i) : (X^(i-d) * U).coeff i = 1 := by
  rw [coeff_X_pow_mul', if_pos (by omega), show i-(i-d) = d by omega, h.lead]

theorem syl_bound (h : Full d U) (hv : V.natDegree ≤ e) (he : d+e ≤ n) (hi : i < n) :
    (syl d U V i).natDegree < n := by
  rcases lt_or_ge i d with hl|hr
  · rw [syl_left hl]
    exact (deg_shift _ hv).trans_lt (by omega)
  · rw [syl_right hr]
    exact (h.high hr).trans_lt hi

theorem res_extend (h : Full d U) (hv : V.natDegree ≤ e) (he : d+e ≤ n) :
    res n d U V = res (d+e) d U V := by
  induction n, he using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [res, det_head (k := n) (l := 1) _ (fun i => X^i)
      (fun _ hi => syl_bound h hv hn hi) ?_, rows_mono, det_one, mul_one]
    · exact ih
    · intro i hi j hj
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      rw [Nat.add_zero, syl_right (by omega), h.one (by omega)]
      simp

theorem res_power (d n : ℕ) (hv : V.coeff 0 = 1) :
    res n d (X^d) V = 1 := by
  apply det_tri_high
  · intro i _ j hj
    rcases lt_or_ge i d with hl|hr
    · rw [syl_left hl, coeff_X_pow_mul', if_neg (by omega)]
    · rw [syl_right hr, ← pow_add, Nat.sub_add_cancel hr, coeff_X_pow, if_neg (by omega)]
  · intro i _
    rcases lt_or_ge i d with hl|hr
    · rw [syl_left hl, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hv]
    · rw [syl_right hr, ← pow_add, Nat.sub_add_cancel hr, coeff_X_pow, if_pos rfl]

theorem res_one (n : ℕ) (h : Full d U) : res n d U 1 = 1 := by
  apply det_tri_low
  · intro i _
    rcases lt_or_ge i d with hl|hr
    · rw [syl_left hl, mul_one]; exact natDegree_X_pow_le _
    · rw [syl_right hr]; exact h.high hr
  · intro i _
    rcases lt_or_ge i d with hl|hr
    · rw [syl_left hl, mul_one, coeff_X_pow, if_pos rfl]
    · rw [syl_right hr]; exact h.one hr

end FQHEResearch.LaughlinE03