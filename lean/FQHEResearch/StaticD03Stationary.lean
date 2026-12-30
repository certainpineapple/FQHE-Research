import FQHEResearch.StaticD03Gram

/-! Stationarity in an orthogonal product basis. -/

namespace FQHEResearch.StaticD03.TK
noncomputable section

variable {n m : ℕ} {K : Fin n → Fin n → ℤ} {T : Fin m → Fin m → ℤ}

theorem quad_sub (hs : ∀ i j, K i j = K j i) (x y : Fin n → ℝ) :
    quad K (x - y) = quad K x + quad K y - 2 * ∑ i, x i * matrix K y i := by
  have hc : ∑ i, y i * matrix K x i = ∑ i, x i * matrix K y i := by
    simp only [matrix, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hs i j]
    ring
  rw [show 2 * (∑ i, x i * matrix K y i) =
      (∑ i, y i * matrix K x i) + ∑ i, x i * matrix K y i by rw [hc, two_mul]]
  unfold quad
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, matrix, mul_sub, Finset.sum_sub_distrib]
  ring

def action (K : Fin n → Fin n → ℤ) (T : Fin m → Fin m → ℤ)
    (g : Fin n → ℝ) (h : Fin m → ℝ) (y : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m) :=
  h j * matrix K (fun k => y k j) i + g i * matrix T (y i) j

theorem joint_dot (g : Fin n → ℝ) (h : Fin m → ℝ) (x y : Fin n → Fin m → ℝ) :
    (∑ i, ∑ j, x i j * action K T g h y i j) =
      (∑ j, h j * ∑ i, x i j * matrix K (fun k => y k j) i) +
      ∑ i, g i * ∑ j, x i j * matrix T (y i) j := by
  simp only [action, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem joint_sub (hs : ∀ i j, K i j = K j i) (ht : ∀ i j, T i j = T j i)
    (g : Fin n → ℝ) (h : Fin m → ℝ) (x y : Fin n → Fin m → ℝ) :
    let Q := joint (quad K) (quad T) g h
    Q (x - y) = Q x + Q y - 2 * ∑ i, ∑ j, x i j * action K T g h y i j := by
  dsimp only
  rw [joint_dot]
  have hd (j : Fin m) : (fun i => (x-y) i j) = (fun i => x i j) - (fun i => y i j) := rfl
  have he (i : Fin n) : (x-y) i = (x i - y i) := rfl
  simp only [joint, hd]
  simp only [he, quad_sub hs, quad_sub ht, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.mul_sum, mul_left_comm (2 : ℝ)]
  ring

theorem stationary {V : Type*} [AddCommGroup V] {q : V → ℝ} (hn : ∀ x, 0 ≤ q x)
    {S : Set V} {y : V} (hy : y ∈ S) {E : ℝ} (he : q y = E)
    (h : ∀ x ∈ S, q (x - y) = q x + q y - 2 * E) : minimum q S = E := by
  rw [minimum_eq hy, he]
  intro x hx
  have h' := hn (x-y)
  rw [h x hx] at h'
  linarith

end
end FQHEResearch.StaticD03.TK