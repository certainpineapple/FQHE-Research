import FQHEResearch.StaticD03Columns

/-! Strict nonadditivity without diagonalizing either Hamiltonian.
An excited south column costs positive north energy. If all such columns
vanish, at least one south row pays the bare pair contact. -/

namespace FQHEResearch.StaticD03
open Set
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : (ι → ℝ) → ℝ} {B : (κ → ℝ) → ℝ} {g : ι → ℝ} {h : κ → ℝ}
  {L : Set ι} {R : Set κ} {a : ι → ℝ} {b : κ → ℝ}

theorem joint_gt_single (hA : Form A) (hp : Strict A) (hB : Form B)
    (hg : ∀ i, 0 < g i) (hh : ∀ k, 0 < h k)
    (ha : ∃ i ∈ L, a i ≠ 0) (hb : Low R b) (hbare : 0 < B b)
    {x : ι → κ → ℝ} (hx : x ∈ both L R a b) :
    mass h b * minimum A (fixed L a) < joint A B g h x := by
  have hn (k : κ) : h k * (b k) ^ 2 * minimum A (fixed L a) ≤
      h k * A (fun i => x i k) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_col hA hb hx k) (hh k).le
  have hm (i : ι) : 0 ≤ g i * B (x i) := mul_nonneg (hg i).le (hB.nonneg _)
  unfold joint mass
  rw [Finset.sum_mul]
  by_cases hnz : ∃ k, k ∉ R ∧ (fun i => x i k) ≠ 0
  · obtain ⟨k, hk, ht⟩ := hnz
    apply lt_add_of_lt_of_nonneg _ (Finset.sum_nonneg fun i _ => hm i)
    apply Finset.sum_lt_sum (fun j _ => hn j)
    refine ⟨k, Finset.mem_univ _, ?_⟩
    simpa [hb k hk] using mul_pos (hh k) (hp _ ht)
  · push_neg at hnz
    obtain ⟨i, hi, hai⟩ := ha
    have hr : x i = a i • b := by
      funext k
      by_cases hk : k ∈ R
      · exact hx i hi k hk
      · simpa [hb k hk] using congrFun (hnz k hk) i
    have hs : 0 < B (x i) := by
      rw [hr, hB.scale]
      exact mul_pos (sq_pos_of_ne_zero hai) hbare
    exact lt_add_of_le_of_pos (Finset.sum_le_sum fun k _ => hn k)
      (Finset.sum_pos' (fun i _ => hm i) ⟨i, Finset.mem_univ i, mul_pos (hg i) hs⟩)

/-- The unnormalized version of (D.10)–(D.11). Attainment is essential here. -/
theorem gap_pos (hA : Form A) (hp : Strict A) (hB : Form B)
    (hg : ∀ i, 0 < g i) (hh : ∀ k, 0 < h k)
    (ha : ∃ i ∈ L, a i ≠ 0) (hb : Low R b) (hbare : 0 < B b) :
    0 < minimum (joint A B g h) (both L R a b) - mass h b * minimum A (fixed L a) := by
  obtain ⟨x, hx, he⟩ := attained (joint_form hA hB hg hh)
    (joint_strict hA hp hB hg hh) (both_closed L R a b) (both_nonempty L R a b)
  rw [he, sub_pos]
  exact joint_gt_single hA hp hB hg hh ha hb hbare hx

end
end FQHEResearch.StaticD03