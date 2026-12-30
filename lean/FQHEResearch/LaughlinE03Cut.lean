import FQHEResearch.LaughlinE03Matched
import FQHEResearch.LaughlinE03Freeze
import FQHEResearch.LaughlinE03Small

/-! Peel off outermost particles until the short rectangle
and its transpose are the two windows of the remaining system. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open FQHEResearch.Laughlin

variable {N a b A B : ℕ}

theorem width_three (a A : ℕ) : width 3 a A = (A : ℤ) + 1 - 2*a := by
  norm_num [width]
  omega

theorem negative_count {t : ℤ} (ht : t < 0) (a : ℕ) (d : ℤ) : count a t d = 0 := by
  haveI : IsEmpty (Rect a t d) := ⟨fun x => (not_le.mpr ht) x.property.1⟩
  exact Fintype.card_eq_zero

theorem block_rank_short (e : Layout N a b) (hc : A+B = flux 3 N + 1)
    (hle : width 3 a A ≤ b) (d : ℤ) :
    (block e 3 A B d).rank = count a (width 3 a A) d := by
  induction N generalizing b B with
  | zero =>
    have he : 0 = a+b := by simpa using Fintype.card_congr e
    apply small_left e (by omega)
    · unfold flux at hc; omega
    · rw [width_three]; omega
  | succ s ih =>
    have he : s+1 = a+b := by simpa using Fintype.card_congr e
    unfold flux at hc
    rw [width_three] at hle
    by_cases hs : s = 0
    · apply small_left e (by omega) (by omega)
      rw [width_three]; omega
    rcases hle.eq_or_lt with h | h
    · have hA : A = s+a := by omega
      have hB : B = s+b := by omega
      subst A B
      rw [matched_width he]
      exact matched_rank he (by omega) e d
    apply le_antisymm (block_left e (by decide) _ _ _)
    by_cases hw : width 3 a A < 0
    · rw [negative_count hw]; exact Nat.zero_le _
    rw [width_three] at hw
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    obtain ⟨B,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 3 ≤ B)
    let f : Layout s a b := (finCongr (by omega : s = a+b)).trans finSumFinEquiv.symm
    have ht := ih f (B := B) (by unfold flux; omega) (by rw [width_three]; omega)
    rw [← ht, rank_layout e (extend f)]
    exact freeze_rank f (by omega) A B d

/-- The cubic Laughlin state reaches the two-sided bound at every offset. -/
theorem block_rank_eq (e : Layout N a b) (hc : A+B = flux 3 N + 1) (d : ℤ) :
    (block e 3 A B d).rank = min (count a (width 3 a A) d) (count b (width 3 b B) d) := by
  apply le_antisymm (block_rank_le e (by decide) hc d)
  have he : N = a+b := by simpa using Fintype.card_congr e
  by_cases hn : N = 0
  · rw [small_left e (by omega) (by unfold flux at hc; omega) (by rw [width_three]; omega)]
    exact min_le_left _ _
  by_cases hw : width 3 a A ≤ b
  · rw [block_rank_short e hc hw]
    exact min_le_left _ _
  have hw' : width 3 b B ≤ a := by
    rw [width_three] at hw ⊢
    unfold flux at hc
    omega
  rw [← rank_opposite e hc, block_rank_short (opposite e) ((Nat.add_comm B A).trans hc) hw']
  exact min_le_right _ _

end FQHEResearch.LaughlinE03