import FQHEResearch.LaughlinE03Sylvester

/-! Multiplication in the monic argument of the resultant. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]

private def insertRows (d l : ℕ) (U : Polynomial R) (i : ℕ) :=
  if d ≤ i ∧ i < d+l then X^(i-d) * U else X^i

private def tailRows (d : ℕ) (p : ℕ → Polynomial R) (i : ℕ) :=
  if i < d then X^i else X^d * p (i-d)

private theorem det_insert {d : ℕ} {U : Polynomial R} (h : Full d U) (n l : ℕ) :
    (rows n (insertRows d l U)).det = 1 := by
  apply det_tri_low
  · intro i _
    unfold insertRows
    split
    · next hi => exact h.high hi.1
    · exact natDegree_X_pow_le _
  · intro i _
    unfold insertRows
    split
    · next hi => exact h.one hi.1
    · simp

private theorem det_tailRows (d k : ℕ) (p : ℕ → Polynomial R) :
    (rows (d+k) (tailRows d p)).det = (rows k p).det := by
  rw [det_tail (tailRows d p) p (by intro i _; simp [tailRows])]
  have he : rows d (tailRows d p) = rows d (fun i => X^i) :=
    rows_congr (fun i hi => if_pos hi)
  rw [he, rows_mono, det_one, one_mul]

theorem res_mul_left {d l e : ℕ} {U W V : Polynomial R}
    (h : Full d U) (hw : Full l W) (hv : V.natDegree ≤ e) :
    res (d+(l+e)) (d+l) (U*W) V = res (l+e) l W V * res (d+e) d U V := by
  let n := d+(l+e)
  let p := insertRows d l U
  let q := tailRows d (syl l W V)
  let t := syl d U V
  have hq : rows n q * rows n t =
      rows n (fun i => if i < d then X^i * V else syl l W V (i-d) * U) := by
    apply rows_mul
    intro i hi
    unfold q tailRows
    split
    · next hlt => rw [combine_one hi]; exact syl_left hlt
    · next hge =>
      refine combine_slab (d := d) (e := l+e) le_rfl
        (syl_bound hw hv le_rfl (by unfold n at hi; omega)) (fun j _ => syl_add d j U V)
  have hp : rows n p * rows n (syl (d+l) (U*W) V) = rows n q * rows n t := by
    rw [hq]
    apply rows_mul
    intro i hi
    unfold p insertRows
    split
    · next hh =>
      rw [if_neg (by omega), syl_left (by omega)]
      rw [combine_first (d := d+l) (U := V) (by unfold n; omega)
        ((h.high hh.1).trans_lt hh.2) (fun _ h => syl_left h), mul_right_comm]
    · next hh =>
      rw [combine_one hi]
      split
      · next hl => exact syl_left (by omega)
      · next hr =>
        rw [syl_right (by omega), syl_right (by omega), Nat.sub_sub]
        simp [mul_assoc, mul_comm, mul_left_comm]
  unfold p q n at hp
  have he := congrArg Matrix.det hp
  rw [det_mul, det_insert h, one_mul, det_mul, det_tailRows] at he
  change res n (d+l) (U*W) V = res (l+e) l W V * res n d U V at he
  rw [res_extend h hv (show d+e ≤ n by unfold n; omega)] at he
  exact he

end FQHEResearch.LaughlinE03