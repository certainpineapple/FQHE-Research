import FQHEResearch.LaughlinE01Block

/-! Vacuum and single-particle cases of the cubic cut. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin Matrix

variable {N a b A B : ℕ} {d : ℤ}

theorem tiny_zero (hA : A ≤ 1) (x : Rect a (width 3 a A) d) :
    x.val = 0 := by
  funext i
  have hx := x.property.2.2.1 i
  have hi := i.isLt
  norm_num [width] at hx
  change x.val i = 0
  omega

theorem tiny_count (hA : A ≤ 1) (d : ℤ) :
    count a (width 3 a A) d ≤ 1 :=
  Fintype.card_le_one_iff.mpr fun x y =>
    Subtype.ext ((tiny_zero hA x).trans (tiny_zero hA y).symm)

def vacuum (ha : a ≤ 1) (hw : 0 ≤ width 3 a A) : Orb 3 a A 0 :=
  ⟨0, fun i => by
    have hi := i.isLt
    norm_num [width] at hw
    change 0 < A
    omega, by simp [root, Nat.choose_eq_zero_of_lt (by omega : a < 2)]⟩

theorem rank_nonzero {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (i : I) (j : J) (h : M i j ≠ 0) : 0 < M.rank := by
  rw [rank_eq_finrank_span_row, Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨⟨M.row i, Submodule.subset_span (Set.mem_range_self i)⟩, fun he => h ?_⟩
  exact congrFun (congrArg Subtype.val he) j

theorem small_left (e : Layout N a b) (hn : N ≤ 1) (hA : A ≤ 1)
    (hw : 0 ≤ width 3 b B) (d : ℤ) :
    (block e 3 A B d).rank = count a (width 3 a A) d := by
  have he : N = a+b := by simpa using Fintype.card_congr e
  have ha : a ≤ 1 := by omega
  apply le_antisymm (block_left e (by decide) _ _ _)
  by_cases h : 0 < count a (width 3 a A) d
  · obtain ⟨x⟩ := Fintype.card_pos_iff.mp h
    have hd : 0 = d := by simpa [tiny_zero hA x] using x.property.2.2.2
    have hx := x.property.1
    subst d
    apply le_trans (tiny_count (a := a) hA _)
    apply rank_nonzero _ (vacuum ha hx) (vacuum (by omega) hw)
    have hv : Δ N = 1 := by
      rw [Δ, chargedVandermonde]
      apply Finset.prod_eq_one
      intro i hi
      have hlt := (Finset.mem_filter.mp hi).2
      have ht : i.1.val < i.2.val := hlt
      omega
    have ht : idx (join e (vacuum ha hx).val
        (Laughlin.flip (flux 3 N) (vacuum (a := b) (by omega) hw).val)) = 0 := by
      ext i
      have hz : flux 3 N = 0 := by unfold flux; omega
      simp only [idx, Finsupp.equivFunOnFinite_symm_apply_toFun, join, Function.comp_apply]
      cases e i <;> simp [Laughlin.flip, vacuum, hz]
    rw [block, of_apply, ht, hv, one_pow, MvPolynomial.coeff_one]
    simp
  · omega

end FQHEResearch.LaughlinE03