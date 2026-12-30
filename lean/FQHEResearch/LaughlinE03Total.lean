import FQHEResearch.LaughlinE03Cut
import Mathlib.Data.Int.Interval

/-! The finite sum over the physical matched range, including the
two degenerate rectangles with no boxes. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin

variable {s a b : ℕ}

theorem matched_offset (hs : s+1 = a+b) (e : Layout (s+1) a b) (d : ℤ) :
    (block e 3 (s+a) (s+b) d).rank = count a b d := by
  rw [block_rank_short e (matched_cut hs) (matched_width hs).le, matched_width hs]

theorem count_support {d : ℤ} (h : count a b d ≠ 0) :
    d ∈ Finset.Icc 0 ((a : ℤ)*b) := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h)
  rw [Finset.mem_Icc, ← x.property.2.2.2]
  refine ⟨Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _, ?_⟩
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => x.property.2.2.1 i
  simpa using he

theorem count_origin (a b : ℕ) : count a b 0 = 1 := by
  let z : Rect a b 0 := ⟨0,by simp, monotone_const, by simp, by simp⟩
  apply le_antisymm
  · have he (x : Rect a b 0) : x.val = 0 := by
      funext i
      have h : (x.val i : ℤ) ≤ ∑ j, (x.val j : ℤ) :=
        Finset.single_le_sum (fun _ _ => Int.natCast_nonneg _) (Finset.mem_univ i)
      rw [x.property.2.2.2] at h
      change x.val i = 0
      omega
    exact Fintype.card_le_one_iff.mpr fun x y => Subtype.ext ((he x).trans (he y).symm)
  · exact Fintype.card_pos_iff.mpr ⟨z⟩

/-- The two dimension inequalities in (56) are equalities. We put the
smaller particle group first for the confluent determinant. -/
theorem matched_hilbert (hs : s+1 = a+b) (hn : 2 ≤ a+b) (ha : a ≤ b) :
    H s (2*a+b-2) a = (a+b).choose a := by
  have hl := matched_bound a b (by omega) (by omega)
  rw [show a+b-1 = s by omega] at hl
  refine le_antisymm ?_ hl
  let m := 2*a+b-2
  have hm : m+b = 2*s := by unfold m; omega
  let D := offsets s a 0 ∪ offsets s b 0
  have hD : Covers s a D := fun x hx => Finset.mem_union_left _ (offsets_cover s a 0 x hx)
  have hD' : Covers s b D := fun x hx => Finset.mem_union_right _ (offsets_cover s b 0 x hx)
  let A := fun d : D => block (layout hs) 3 (s+a) (s+b) d.val
  let V := LinearMap.range (readRows A (sample s b m D))
  rw [← matched_total hs hn (layout hs) hD hD']
  refine le_trans ?_ (readRows_rank A (sample s b m D))
  refine Submodule.finrank_mono ?_
  rw [proj, LinearMap.range_comp, Submodule.range_subtype, fil, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  change bar s m (word s a u) ∈ V
  rw [word, map_prod]
  exact recover hs (by omega) rfl V (grid_in_rows hs hm ha hD)
    (fun i => (u i).val) (fun i => Nat.le_of_lt_succ (u i).isLt)

/-- Total matched rank in the angular-momentum range 0 ≤ d ≤ ab. -/
theorem total_rank (hs : s+1 = a+b) (e : Layout (s+1) a b) :
    ∑ d ∈ Finset.Icc 0 ((a : ℤ)*b), (block e 3 (s+a) (s+b) d).rank = (a+b).choose a := by
  by_cases hn : 2 ≤ a+b
  · let T := Finset.Icc 0 ((a : ℤ)*b)
    let D := T ∪ (offsets s a 0 ∪ offsets s b 0)
    have hD : Covers s a D := fun x hx => Finset.mem_union_right _
      (Finset.mem_union_left _ (offsets_cover s a 0 x hx))
    have hD' : Covers s b D := fun x hx => Finset.mem_union_right _
      (Finset.mem_union_right _ (offsets_cover s b 0 x hx))
    have ht := matched_total hs hn e hD hD'
    rw [Finset.sum_coe_sort D (fun d => (block e 3 (s+a) (s+b) d).rank)] at ht
    refine Eq.trans (Finset.sum_subset (show T ⊆ D from Finset.subset_union_left) ?_) ht
    intro d _ hd
    rw [matched_offset hs]
    by_contra h
    exact hd (count_support h)
  · simp_rw [matched_offset hs]
    rcases (show a = 0 ∨ b = 0 by omega) with rfl | rfl <;> simp [count_origin]
    exact count_origin a 0

end FQHEResearch.LaughlinE03