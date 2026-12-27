import FQHEResearch.LaughlinE01Slices
import FQHEResearch.LaughlinE01Rank
import FQHEResearch.LaughlinE01Reflection

/-! Paper X, (X.A)–(X.3). Both windows are cut directly out of Δ_N^m.
The south-pole index is Nφ minus the original orbital index. -/

open MvPolynomial Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin
variable {N a b m A B : ℕ} {d : ℤ}

def flux (m N : ℕ) := m * (N-1)

def block (e : Layout N a b) (m A B : ℕ) (d : ℤ) :
    Matrix (Orb m a A d) (Orb m b B d) ℂ :=
  Matrix.of fun x y =>
    coeff (idx (join e x.val (flip (flux m N) y.val))) (Δ N ^ m)

theorem block_left (e : Layout N a b) (hm : 0 < m) (A B : ℕ) (d : ℤ) :
    (block e m A B d).rank ≤ count a (width m a A) d := by
  choose f hf he using fun y : Orb m b B d => slice_factor e m hm (flip (flux m N) y.val)
  have h : block e m A B d = windowMatrix m A d f := by
    ext x y
    rw [block, of_apply, ← coeff_separate, windowMatrix, of_apply, ← he]
    rfl
  rw [h]
  exact window_rank_le hm A d f hf

def opposite (e : Layout N a b) : Layout N b a := e.trans (Equiv.sumComm _ _)

theorem join_opposite (e : Layout N a b) (x : Exp a) (y : Exp b) :
    join (opposite e) y x = join e x y := by
  funext i
  simp only [join, Function.comp_apply, opposite, Equiv.trans_apply]
  cases e i <;> rfl

theorem block_reflect (e : Layout N a b) (hcut : A+B = flux m N + 1) (d : ℤ) :
    block (opposite e) m B A d =
      (parity (Fin.revPerm (n := N)) ^ m) • (block e m A B d)ᵀ := by
  ext y x
  let q := join e x.val (flip (flux m N) y.val)
  have hb (i : Fin N) : q i ≤ flux m N := by
    have hx := x.property.1
    simp only [q, join, Function.comp_apply]
    cases e i with
    | inl k =>
      change x.val k ≤ flux m N
      have := hx k
      omega
    | inr k => exact Nat.sub_le _ _
  have he : join (opposite e) y.val (flip (flux m N) x.val) = flip (flux m N) q := by
    rw [join_opposite]
    funext i
    simp only [flip, q, join, Function.comp_apply]
    cases e i with
    | inl k => rfl
    | inr k =>
      have := y.property.1 k
      change y.val k = flux m N - (flux m N - y.val k)
      omega
  rw [block, of_apply, he, smul_apply, transpose_apply, block, of_apply, smul_eq_mul]
  exact reflected_coeff m q hb

theorem rank_scalar {I J : Type} [Fintype J] (M : Matrix I J ℂ)
    (z : ℂ) (hz : z ≠ 0) : (z • M).rank = M.rank := by
  apply le_antisymm
  · apply rank_ker_le
    intro x hx
    rw [smul_mulVec_assoc, hx, smul_zero]
  · apply rank_ker_le
    intro x hx
    rw [smul_mulVec_assoc] at hx
    exact (smul_eq_zero.mp hx).resolve_left hz

theorem rank_opposite (e : Layout N a b) (hcut : A+B = flux m N + 1) (d : ℤ) :
    (block (opposite e) m B A d).rank = (block e m A B d).rank := by
  rw [block_reflect e hcut, rank_scalar _ _ (pow_ne_zero _ (parity_ne _)), rank_transpose]

/-- Equation (3), labelled orbital coordinates. -/
theorem block_rank_le (e : Layout N a b) (hm : 0 < m)
    (hcut : A+B = flux m N + 1) (d : ℤ) :
    (block e m A B d).rank ≤ min (count a (width m a A) d) (count b (width m b B) d) := by
  apply le_min (block_left e hm A B d)
  rw [← rank_opposite e hcut]
  exact block_left _ hm B A d

end FQHEResearch.Laughlin
