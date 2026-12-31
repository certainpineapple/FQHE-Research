import FQHEResearch.PairedH03Scene

/-! Two opposite colors are compulsory on every stationary pair.
The leading order at a displaced third particle forces it to be blue. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {n : ℕ}
  {u : I → Fin n × Bool} {B : Finset I} {K L : Finset (Fin n)}

structure Split (u : I → Fin n × Bool) (B : Finset I) : Prop where
  red : Set.InjOn u ↑(univ \ B)
  blue : Set.InjOn u ↑B

theorem split_of_paint {h : ℂ[X]} {z : Fin n → ℂ}
    (hn : paint h (shift z ∘ u) univ B ≠ 0) : Split u B := by
  constructor
  · intro i hi j hj he
    by_contra hne
    apply hn
    rw [paint,red_zero hi hj hne (congrArg (shift z) he),zero_mul]
  · intro i hi j hj he
    by_contra hne
    exact hn (both_blue _ (subset_univ _) hi hj hne (congrArg (shift z) he))

theorem Split.base (h : Split u B) (H : Scene u K L) {i : Fin n} (hi : i ∈ K) :
    (slots u i false ∩ B).card = 1 := by
  have hb : (slots u i false ∩ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj l hl
    exact h.blue (mem_inter.mp hj).2 (mem_inter.mp hl).2
      ((mem_slots.mp (mem_inter.mp hj).1).trans (mem_slots.mp (mem_inter.mp hl).1).symm)
  have hr : (slots u i false \ B).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj l hl
    exact h.red (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hj).2⟩)
      (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hl).2⟩)
      ((mem_slots.mp (mem_sdiff.mp hj).1).trans (mem_slots.mp (mem_sdiff.mp hl).1).symm)
  have := card_inter_add_card_sdiff (slots u i false) B
  rw [H.base,bit,if_pos hi] at this
  omega

theorem cost_triple (g : ℕ) (hg : g ≤ 3) : 2 ≤ cost 3 g ∧ (cost 3 g ≤ 2 → g = 2) := by
  interval_cases g <;> decide

theorem sum_bit (K : Finset (Fin n)) : ∑ i, bit K i = K.card := by
  simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one]

theorem Scene.triple (H : Scene u K L) (B : Finset I)
    (hc : totalCost (Prod.fst ∘ u) B ≤ 2 * L.card) {i : Fin n} (hi : i ∈ L) :
    (packet (Prod.fst ∘ u) i ∩ B).card = 2 := by
  let v := Prod.fst ∘ u
  have h (j) (hj : j ∈ L) :
      2 ≤ cost (packet v j).card (packet v j ∩ B).card ∧
      (cost (packet v j).card (packet v j ∩ B).card ≤ 2 → (packet v j ∩ B).card = 2) := by
    have he : (packet v j).card = 3 := by simp [v,H.size,bit,hj,H.sub hj]
    rw [he]
    exact cost_triple _ ((card_le_card inter_subset_left).trans he.le)
  apply (h i hi).2
  by_contra! hn
  apply not_lt_of_ge hc
  rw [← sum_bit L,mul_sum,totalCost]
  apply sum_lt_sum
  · intro j _
    by_cases hj : j ∈ L
    · rw [bit,if_pos hj,mul_one]
      exact (h j hj).1
    simp [bit,hj]
  exact ⟨i,mem_univ _,by rw [bit,if_pos hi,mul_one]; exact hn⟩

end FQHEResearch.PairedH03.Graph
