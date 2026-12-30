import FQHEResearch.LaughlinE03ResLeft

/-! Multiplication in the second argument, normalized at zero. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]

private def liftRows (k : ℕ) (p : ℕ → Polynomial R) (i : ℕ) :=
  if i < k then p i else X^i

private def mixRows (d e : ℕ) (W : Polynomial R) (i : ℕ) :=
  if d ≤ i ∧ i < d+e then X^i * W else X^i

private theorem det_liftRows (k f : ℕ) (p : ℕ → Polynomial R) :
    (rows (k+f) (liftRows k p)).det = (rows k p).det := by
  have he : rows k (liftRows k p) = rows k p := rows_congr fun _ hi => if_pos hi
  rw [det_tail (liftRows k p) (fun i => X^i) (by intro i _; simp [liftRows, pow_add]),
    he, rows_mono, det_one, mul_one]

private theorem det_mixRows {W : Polynomial R} (hw : W.coeff 0 = 1) (d e n : ℕ) :
    (rows n (mixRows d e W)).det = 1 := by
  apply det_tri_high
  · intro i _ j hj
    unfold mixRows
    split
    · rw [coeff_X_pow_mul', if_neg (by omega)]
    · rw [coeff_X_pow, if_neg (by omega)]
  · intro i _
    unfold mixRows
    split
    · rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, hw]
    · simp

theorem res_mul_right {d e f : ℕ} {U V W : Polynomial R} (h : Full d U)
    (hv : V.natDegree ≤ e) (hw : W.natDegree ≤ f) (hc : W.coeff 0 = 1) :
    res (d+e+f) d U (V*W) = res (d+e) d U V * res (d+f) d U W := by
  let n := d+e+f
  let p := mixRows d e W
  let q := liftRows (d+e) (syl d U V)
  let t := syl (d+e) (X^e * U) W
  have hq : rows n q * rows n t =
      rows n (fun i => if i < d+e then syl d U V i * W else X^(i-d) * U) := by
    apply rows_mul
    intro i hi
    unfold q liftRows
    split
    · next hlt =>
      exact combine_first (d := d+e) (by unfold n; omega)
        (syl_bound h hv le_rfl hlt) (fun _ h => syl_left h)
    · next hge =>
      rw [combine_one hi, show t i = X^(i-(d+e)) * (X^e * U) from syl_right (show d+e ≤ i by omega),
        ← mul_assoc, ← pow_add, show i-(d+e)+e = i-d by omega]
  have hp : rows n p * rows n (syl d U (V*W)) = rows n q * rows n t := by
    rw [hq]
    apply rows_mul
    intro i hi
    unfold p mixRows
    split
    · next hh =>
      rw [if_pos hh.2, syl_right hh.1, show X^i * W = X^d * (X^(i-d) * W) by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hh.1]]
      rw [combine_slab (d := d) (e := e+f) (U := U) (by unfold n; omega)
        ((deg_shift _ hw).trans_lt (by omega)) (fun j _ => syl_add _ _ _ _), mul_right_comm]
    · next hh =>
      rw [combine_one hi]
      split
      · next hl => rw [syl_left (by omega), syl_left (by omega), mul_assoc]
      · next hr => exact syl_right (by omega)
  unfold p q t n at hp
  have he := congrArg Matrix.det hp
  rw [det_mul, det_mixRows hc, one_mul, det_mul,
    det_liftRows] at he
  have hx : Full e (X^e : Polynomial R) := ⟨natDegree_X_pow_le _, by simp⟩
  have ht := res_mul_left hx h hw
  rw [res_power _ _ hc, mul_one, ← add_assoc, add_comm e d] at ht
  have hz : res (d+e+f) (d+e) (X^e * U) W = res (d+f) d U W := ht
  unfold res at hz
  rw [hz] at he
  exact he

end FQHEResearch.LaughlinE03