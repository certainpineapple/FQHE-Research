import FQHEResearch.StaticD03Product

/-! Arbitrary low directions in an orthogonal (not necessarily unit) basis.
For higher p the pair Vandermonde need not be a single occupation. -/

namespace FQHEResearch.StaticD03
open Set
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : (ι → ℝ) → ℝ} {B : (κ → ℝ) → ℝ} {g : ι → ℝ} {h : κ → ℝ}
  {L : Set ι} {R : Set κ} {a : ι → ℝ} {b : κ → ℝ}

def Low (R : Set κ) (b : κ → ℝ) := ∀ j, j ∉ R → b j = 0

theorem mass_pos (hg : ∀ i, 0 < g i) (ha : ∃ i, a i ≠ 0) : 0 < mass g a := by
  obtain ⟨i, hi⟩ := ha
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hg k).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hg i) (sq_pos_of_ne_zero hi)⟩

omit [Fintype κ] in
theorem weighted_col (hA : Form A) (hb : Low R b)
    {x : ι → κ → ℝ} (hx : x ∈ both L R a b) (j : κ) :
    (b j) ^ 2 * minimum A (fixed L a) ≤ A (fun i => x i j) := by
  by_cases hz : b j = 0
  · simpa [hz] using hA.nonneg (fun i => x i j)
  have hj : j ∈ R := by_contra fun h => hz (hb j h)
  have hl : (b j)⁻¹ • (fun i => x i j) ∈ fixed L a := by
    intro i hi
    change (b j)⁻¹ * x i j = a i
    rw [hx i hi j hj, mul_comm (a i), inv_mul_cancel_left₀ hz]
  have hm := minimum_le (fun y _ => hA.nonneg y) hl
  rw [hA.scale, inv_pow, inv_mul_eq_div] at hm
  exact (le_div_iff₀' (sq_pos_of_ne_zero hz)).mp hm

theorem columns_le (hA : Form A) (hB : Form B) (hg : ∀ i, 0 < g i)
    (hh : ∀ j, 0 < h j) (hb : Low R b) {x : ι → κ → ℝ} (hx : x ∈ both L R a b) :
    mass h b * minimum A (fixed L a) ≤ joint A B g h x := by
  unfold joint mass
  rw [Finset.sum_mul]
  apply le_add_of_le_of_nonneg
  · exact Finset.sum_le_sum fun j _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (weighted_col hA hb hx j) (hh j).le
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hg i).le (hB.nonneg _)

theorem passive_minimum (hA : Form A) (hp : Strict A) (hB : Form B)
    (hg : ∀ i, 0 < g i) (hh : ∀ j, 0 < h j) (hb : Low R b) (hz : B b = 0)
    (L : Set ι) (a : ι → ℝ) :
    minimum (joint A B g h) (both L R a b) = mass h b * minimum A (fixed L a) := by
  obtain ⟨x, hx, hm⟩ := attained hA hp (fixed_closed L a) ⟨a, fun _ _ => rfl⟩
  have he : joint A B g h (tensor x b) = mass h b * minimum A (fixed L a) := by
    rw [joint_tensor hA hB, hm, hz, mul_zero, add_zero]
  rw [← he]
  exact minimum_eq (tensor_mem hx (fun _ _ => rfl)) fun y hy =>
    he.le.trans (columns_le hA hB hg hh hb hy)

end
end FQHEResearch.StaticD03