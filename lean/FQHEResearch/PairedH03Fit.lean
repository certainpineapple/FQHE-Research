import FQHEResearch.PairedH03SceneOrder

/-! A surviving placement uses at least one blue particle for each
pair and a second for every displaced third particle. At equality all
remaining singleton labels are red. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {n : ℕ}
  {u : I → Fin n × Bool} {B : Finset I} {K L : Finset (Fin n)}

theorem Split.extra (h : Split u B) (H : Scene u K L)
    (hc : totalCost (Prod.fst ∘ u) B ≤ 2 * L.card) (i : Fin n) :
    (slots u i true ∩ B).card = bit L i := by
  have he : (slots u i true ∩ B).card ≤ (slots u i true).card := card_le_card inter_subset_left
  rw [H.extra] at he
  by_cases hi : i ∈ L
  · have ht := H.triple B hc hi
    rw [packet_blue,h.base H (H.sub hi)] at ht
    rw [bit,if_pos hi]
    omega
  rw [bit,if_neg hi] at he ⊢
  omega

theorem Split.base_le (h : Split u B) (H : Scene u K L) (i : Fin n) :
    bit K i ≤ (slots u i false ∩ B).card := by
  by_cases hi : i ∈ K
  · rw [bit,if_pos hi,h.base H hi]
  simp [bit,hi]

theorem fixed_count (u : I → Fin n × Bool) (B : Finset I) :
    (∑ i, (slots u i false ∩ B).card) + (∑ i, (slots u i true ∩ B).card) = B.card := by
  have ht := packet_sum (Prod.fst ∘ u) B (fun _ => 1)
  simpa [packet_blue,sum_add_distrib] using ht

theorem Split.count_le (h : Split u B) (H : Scene u K L) (hc : totalCost (Prod.fst ∘ u) B ≤
    2 * L.card) : K.card + L.card ≤ B.card := by
  have ht := fixed_count u B
  simp only [h.extra H hc,sum_bit] at ht
  rw [← ht,← sum_bit K]
  exact Nat.add_le_add_right (sum_le_sum fun i _ => h.base_le H i) _

theorem fit_of_leading (H : Scene u K L) {z : Fin n → ℂ} {h : ℂ[X]}
    (hn : ¬X^(2*L.card+1) ∣ paint h (shift z ∘ u) univ B) (hb : B.card ≤ K.card+L.card) :
    K.card+L.card = B.card ∧ Fits u B K L := by
  have hs := split_of_paint (h:=h) (z:=z) (u:=u) (B:=B) (fun hz => hn (by rw [hz]; exact dvd_zero _))
  have hc : totalCost (Prod.fst ∘ u) B ≤ 2 * L.card := by
    by_contra! he
    exact hn ((pow_dvd_pow X he).trans (compound u z h))
  refine ⟨le_antisymm (hs.count_le H hc) hb,⟨H,?_,hs.extra H hc⟩⟩
  intro i
  apply le_antisymm _ (hs.base_le H i)
  by_contra! hi
  have he : ∑ i, bit K i < ∑ i, (slots u i false ∩ B).card :=
    sum_lt_sum (fun j _ => hs.base_le H j) ⟨i,mem_univ _,hi⟩
  have ht := fixed_count u B
  simp only [hs.extra H hc,sum_bit] at ht he
  omega

end FQHEResearch.PairedH03.Graph
