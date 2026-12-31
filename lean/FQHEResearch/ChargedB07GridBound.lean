import FQHEResearch.ChargedB07Internal

/-! The only shortfall for clusters of size at most five occurs for
two matched pairs and one singleton. The coefficient polynomial
supplies the missing order of vanishing there. -/

namespace FQHEResearch.TwoHoles.Grid

def floor : ℕ → ℕ
  | 3 => 2
  | 4 => 6
  | 5 => 11
  | _ => 0

set_option maxRecDepth 5000 in
private theorem table :
    ∀ a b c : Fin 6,
      let l := a.val
      let r := b.val
      let u := c.val
      floor (l + (r + u)) + l + r + u + min l r ≤
        l*l + r*r + u*u + l*r + l*u + r*u ∨ (l = 2 ∧ r = 2 ∧ u = 1) := by
  decide +kernel

variable {k b : ℕ} {S : Finset (V k b)}

theorem short (hs : S.card ≤ 5) (h : internal S < floor S.card) :
    S.card = 5 ∧ internal S = 10 ∧ (lhs S ∩ rhs S).card = 2 ∧ (singles S).card = 1 := by
  have hl := Finset.card_le_card (show lhs S ∩ rhs S ⊆ lhs S from Finset.inter_subset_left)
  have hr := Finset.card_le_card (show lhs S ∩ rhs S ⊆ rhs S from Finset.inter_subset_right)
  have hm := le_min hl hr
  have he := size S
  have hc := count S
  dsimp only at hc
  rw [he] at h
  have ht := table ⟨(lhs S).card,by omega⟩ ⟨(rhs S).card,by omega⟩
    ⟨(singles S).card,by omega⟩
  dsimp only at ht
  rcases ht with ht|⟨a,b,c⟩
  · omega
  rw [a,b,c] at hc he h
  change internal S < 11 at h
  omega

theorem short_labels (hs : S.card ≤ 5) (h : internal S < floor S.card) :
    ∃ i j : Fin k, ∃ t : Fin b, i ≠ j ∧ left i ∈ S ∧ right i ∈ S ∧
      left j ∈ S ∧ right j ∈ S ∧ lone t ∈ S := by
  obtain ⟨_,_,hm,ht⟩ := short hs h
  obtain ⟨i,j,hij,hij'⟩ := Finset.card_eq_two.mp hm
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp ht
  have hi : i ∈ lhs S ∩ rhs S := by rw [hij']; simp
  have hj : j ∈ lhs S ∩ rhs S := by rw [hij']; simp
  have hh : t ∈ singles S := by rw [ht]; simp
  simp only [Finset.mem_inter,mem_lhs,mem_rhs,mem_singles] at hi hj hh
  exact ⟨i,j,t,hij,hi.1,hi.2,hj.1,hj.2,hh⟩

end FQHEResearch.TwoHoles.Grid
