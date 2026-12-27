import FQHEResearch.LaughlinE01Block

/-! Conservation of the two offsets in (X.B). -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.Laughlin

variable {N a b m A B : ℕ} {d d' : ℤ}

theorem size_join (e : Layout N a b) (x : Exp a) (y : Exp b) :
    size (join e x y) = size x + size y := by
  unfold size
  rw [← Equiv.sum_comp e.symm (fun i => ((join e x y i) : ℤ)), Fintype.sum_sum_type]
  simp [join]

theorem size_flip (k : ℕ) (y : Exp b) (hy : ∀ i, y i ≤ k) :
    size (flip k y) = (b : ℤ) * k - size y := by
  have he (i) : (flip k y i : ℤ) = (k : ℤ) - y i := Nat.cast_sub (hy i)
  simp only [size, he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem root_balance (e : Layout N a b) (m : ℕ) :
    (root m a : ℤ) + (b : ℤ) * flux m N - root m b = root m N := by
  have hn : N = a+b := by simpa using Fintype.card_congr e
  have hr (s : ℕ) : 2 * (root m s : ℤ) = (m : ℤ) * s * (s-1) := by
    have he : 2 * root m s = m * (s * (s-1)) := by
      rw [root, mul_left_comm, double_choose]
    cases s with
    | zero => simp [root]
    | succ s =>
      have h := congrArg (fun k : ℕ => (k : ℤ)) he
      simpa [Nat.cast_sub (Nat.succ_pos s), mul_assoc] using h
  by_cases h : N = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb, h, root]
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [mul_sub, mul_add, hr, hr, hr, flux, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N),
    Nat.cast_one, hn, Nat.cast_add]
  ring

/-- Opposite-pole labelling makes all off-diagonal offset sectors vanish. -/
theorem off_block_zero (e : Layout N a b) (hc : A+B = flux m N+1)
    (x : Orb m a A d) (y : Orb m b B d') (hd : d ≠ d') :
    coeff (idx (join e x.val (flip (flux m N) y.val))) (Δ N ^ m) = 0 := by
  have hg : (Δ N ^ m).IsHomogeneous (root m N) := by
    rw [root, mul_comm]; exact (delta_grade N).pow _
  apply hg.coeff_eq_zero
  intro h
  have hs : size (join e x.val (flip (flux m N) y.val)) = root m N := by
    rw [← size_degree, h]
  rw [size_join, size_flip _ _ (fun i => by have := y.property.1 i; omega),
    show size x.val = _ from x.property.2, show size y.val = _ from y.property.2] at hs
  have := root_balance e m
  omega

end FQHEResearch.Laughlin
