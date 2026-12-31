import FQHEResearch.StaticD06BareCells
import FQHEResearch.StaticD06Connected

/-! A uniform bound on the uneliminated energy. We only need a
constant depending on p, so no optimal estimate is used here. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05
noncomputable section

def bareLimit (p : ℕ) := scale p * 4^p

theorem bareLimit_pos (p : ℕ) : 0 < bareLimit p := mul_pos (scale_pos _) (by positivity)

theorem jet_ground (p j : ℕ) (z : ℂ) :
    jetComplex p j (groundVec z) ≤ bareLimit p * ‖z‖^2 := by
  rcases lt_or_ge j p with h|h
  · have hw : (1:ℝ) ≤ oscillatorWeight 1 j := by exact_mod_cast oscillatorWeight_pos 1 j
    refine (le_mul_of_one_le_left (jetComplex_nonneg _ _ _) hw).trans ?_
    rw [jetComplex_formula h,show complexCost p j (groundVec z) = ‖z‖^2 by
      simp [complexCost,groundVec]]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) h.le) (scale_pos p).le) (sq_nonneg _)
  · rw [jetComplex,pair_cutoff h,pair_cutoff h,zero_add]
    exact mul_nonneg (bareLimit_pos p).le (sq_nonneg _)

theorem flat_ground (p j k : ℕ) (z : ℂ) :
    flat p j k (groundCell z) ≤ bareLimit p * ‖z‖^2 := by
  rw [groundCell,flat_encode,side_column]
  exact jet_ground _ _ _

variable {p M : ℕ} {f : P 4}

theorem bare_edge (hp : 3 ≤ p) (hm : p ≤ M) (hs : Physical p f) (hf : Relative 4 M f)
    (e : Edge) :
    oscillatorContact p M e (lowest f) ≤ bareLimit p * fockMass M f := by
  let t := chart e
  obtain ⟨w,hw,h⟩ : ∃ w : Choice, w.energy p M t (lowest f) = oscillatorContact p M e (lowest f)
      ∧ (w = .first ∨ w = .second) := by
    rcases all_edges e with he|he
    · exact ⟨.first,congrArg (fun i => oscillatorContact p M i (lowest f)) he.symm,Or.inl rfl⟩
    · exact ⟨.second,congrArg (fun i => oscillatorContact p M i (lowest f)) he.symm,Or.inr rfl⟩
  rw [← hw,w.exact_formula hm (lowest_mem hf) (lowest_supported hp hs hf t),parseval t hf]
  have hu : (∑ a ∈ allowed p M, ‖coefficient M t f a‖^2) ≤
      ∑ a ∈ grid M, ‖coefficient M t f a‖^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (bareLimit_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [lowest_sample hf t (Finset.mem_filter.mp ha).1,Choice.cost,ground_reverse]
  rcases h with rfl|rfl <;> exact flat_ground _ _ _ _

theorem bare_total (hp : 3 ≤ p) (hm : p ≤ M) (hs : Physical p f) (hf : Relative 4 M f) :
    fullGap p M f ≤ 6 * bareLimit p * fockMass M f := by
  rw [fullGap_eq hf]
  refine (sub_le_self _ (Finset.sum_nonneg fun e _ => singleValue_nonneg hf p e)).trans ?_
  have ht : oscFull p M f ≤ oscTotal p M (lowest f) :=
    StaticD03.minimum_le (fun _ _ => Finset.sum_nonneg fun _ _ => oscillator_nonneg _ _ _ _)
      (lowest_mem hf)
  refine ht.trans ((Finset.sum_le_sum (s := Finset.univ) fun e _ => bare_edge hp hm hs hf e).trans_eq ?_)
  simp [Edge,mul_assoc]

end
end FQHEResearch.StaticD06
