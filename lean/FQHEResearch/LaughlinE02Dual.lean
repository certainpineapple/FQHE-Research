import FQHEResearch.LaughlinE02Shuffle
import FQHEResearch.LaughlinE02Jacobi
import FQHEResearch.LaughlinE02Minor

/-! Exact determinant duality for transposed labels. -/

open MvPolynomial Matrix Equiv
noncomputable section
namespace FQHEResearch.Laughlin.Boson
variable {N a b A B : ℕ} {d : ℤ}

def twist (N : ℕ) (d : ℤ) := (-1 : ℂ)^d.toNat * parity (Fin.revPerm (n := N))

theorem twist_sq (N : ℕ) (d : ℤ) : twist N d ^ 2 = 1 := by
  rw [twist, mul_pow, parity_sq, mul_one, ← pow_mul, Nat.mul_comm, pow_mul]
  simp

theorem top_determinant (hn : N = a+b) (q : Label a N d) (M : Sq N Y) :
    (M.submatrix (standard hn) (pack hn q)).det = eps Y (shuffle hn q) * M.det := by
  let σ := shuffle hn q
  have he : M.submatrix (standard hn) (pack hn q) =
      (M.submatrix id σ).submatrix (standard hn) (standard hn) := by
    ext i j
    simp [σ, shuffle]
  rw [he, det_submatrix_equiv_self, det_permute']
  rfl

theorem det_changeTest (hn : N = a+b) (q : Label a N d) (A : ℕ) :
    ((changeTest N (series N A)).submatrix (standard hn) (pack hn q)).det =
      C (twist N d) := by
  rw [top_determinant, change_det, eps, shuffle_sign, eps, twist, parity, map_mul,
    map_pow, map_neg, map_one, map_intCast, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem det_back (hn : N = a+b) (q : Label a N d) (z : Label b B d)
    (hz : z.val = trRows b q.val) (A : ℕ) :
    (((southern N (series N A)).submatrix (pack hn q) (standard hn)).submatrix
      Sum.inr Sum.inr).det = minor (dual N A) z := by
  rw [minor, ← det_transpose]
  congr 1
  ext i j : 1
  change southern N (series N A) (backIndex hn q j) (standard hn (.inr i)) =
    dual N A (i.val + cols z j)
  rw [standard_inr, southern, of_apply, dual, cols, hz]
  have := tr_le q.val j
  simp only [backIndex, last]
  split_ifs <;> first | omega | rfl | (congr 1; omega)

def testSeq (N A k : ℕ) : Y :=
  (if k = N-1 then 1 else 0) + probe ℂ A k

theorem det_front (hn : N = a+b) (hA : A ≤ N-1) (q : Label a N d) :
    (((changeTest N (series N A)).submatrix (standard hn) (pack hn q)).submatrix
      Sum.inl Sum.inl).det = minor (testSeq N A) q := by
  unfold minor
  congr 1
  ext i j : 1
  change changeTest N (series N A) (standard hn (.inl i)) (frontIndex q j) =
    testSeq N A (i.val + cols q j)
  rw [standard_inl, changeTest, of_apply]
  simp only [first, frontIndex, series, probe, testSeq]
  split_ifs <;> first | omega | (simp only [add_zero, zero_add]; try congr 1 <;> omega)

theorem transpose_minor (hn : N = a+b) (hA : A ≤ N-1) (q : Label a N d)
    (z : Label b B d) (hz : z.val = trRows b q.val) :
    minor (dual N A) z = C (twist N d) * minor (testSeq N A) q := by
  have he := jacobi ((southern N (series N A)).submatrix (pack hn q) (standard hn))
    ((changeTest N (series N A)).submatrix (standard hn) (pack hn q)) (by
      rw [submatrix_mul_equiv, inverse_hankel, submatrix_one_equiv])
  rw [det_back hn q z hz, det_front hn hA, det_changeTest] at he
  rw [← he, ← mul_assoc, ← pow_two, ← map_pow, twist_sq, map_one, one_mul]

end FQHEResearch.Laughlin.Boson
