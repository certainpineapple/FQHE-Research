import FQHEResearch.LaughlinE03Projection
import FQHEResearch.LaughlinE03Rectangles

/-! Total rank and saturation for a transposed pair of rectangles. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin MvPolynomial

variable {N s a b A B : ℕ} {D : Finset ℤ}

theorem rank_layout (e f : Layout N a b) (m A B : ℕ) (d : ℤ) :
    (block e m A B d).rank = (block f m A B d).rank := by
  let σ := e.trans f.symm
  have h : block e m A B d = (parity σ ^ m) • block f m A B d := by
    ext x y
    let q := join f x.val (Laughlin.flip (flux m N) y.val)
    have he : q ∘ σ = join e x.val (Laughlin.flip (flux m N) y.val) := by
      funext i; simp [q,σ,join]
    have ht := read_rename σ q (Δ N ^ m)
    rw [he, map_pow, rename_delta, mul_pow,
      ← map_intCast (C : ℂ →+* Laughlin.P N), ← map_pow, coeff_C_mul] at ht
    exact ht.symm
  rw [h, rank_scalar _ _ (pow_ne_zero _ (parity_ne σ))]

theorem matched_width (hs : s+1 = a+b) : width 3 a (s+a) = b := by
  norm_num [width]
  omega

theorem matched_cut (hs : s+1 = a+b) : s+a + (s+b) = flux 3 (s+1) + 1 := by
  unfold flux
  omega

theorem matched_total (hs : s+1 = a+b) (hn : 2 ≤ a+b) (e : Layout (s+1) a b)
    (hD : Covers s a D) (hD' : Covers s b D) :
    ∑ d : D, (block e 3 (s+a) (s+b) d.val).rank = (a+b).choose a := by
  apply le_antisymm
  · refine le_trans ?_ (sum_count_le a b D)
    apply Finset.sum_le_sum
    intro d _
    rw [← matched_width hs]
    exact block_left e (by decide) _ _ _
  rcases le_total a b with hab | hba
  · refine (matched_total_lower hs hn hab hD).trans ?_
    exact Finset.sum_le_sum fun d _ => (rank_layout _ e _ _ _ _).le
  · have ht : s+1 = b+a := by omega
    rw [Nat.choose_symm_add, Nat.add_comm a b]
    refine (matched_total_lower ht (by omega) hba hD').trans ?_
    apply Finset.sum_le_sum
    intro d _
    rw [rank_layout _ (opposite e), rank_opposite e (matched_cut hs)]

theorem matched_rank (hs : s+1 = a+b) (hn : 2 ≤ a+b) (e : Layout (s+1) a b) (d : ℤ) :
    (block e 3 (s+a) (s+b) d).rank = count a b d := by
  let D := offsets s a d ∪ offsets s b d
  have hD : Covers s a D := fun x hx => Finset.mem_union_left _ (offsets_cover s a d x hx)
  have hD' : Covers s b D := fun x hx => Finset.mem_union_right _ (offsets_cover s b d x hx)
  have h (i : ℤ) : (block e 3 (s+a) (s+b) i).rank ≤ count a b i := by
    rw [← matched_width hs]
    exact block_left e (by decide) _ _ _
  refine (h d).eq_or_lt.resolve_right fun hl => ?_
  let i : D := ⟨d, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
  have ht : ∑ j : D, (block e 3 (s+a) (s+b) j.val).rank < ∑ j : D, count a b j.val :=
    Finset.sum_lt_sum (fun j _ => h j.val) ⟨i, Finset.mem_univ _, hl⟩
  rw [matched_total hs hn e hD hD'] at ht
  exact (not_lt_of_ge (sum_count_le a b D)) ht

end FQHEResearch.LaughlinE03