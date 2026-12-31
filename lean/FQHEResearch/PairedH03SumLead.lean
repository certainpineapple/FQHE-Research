import FQHEResearch.PairedH03Vanishing

/-! A nonempty family of identical leading polynomials survives
averaging, even if other summands have strictly higher order. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

theorem sum_lead {I : Type} [Fintype I] {n : ℕ} {P : ℂ[X]}
    (hP : Starts n P) (f : I → ℂ[X]) (hi : ∃ i, f i = P)
    (hf : ∀ i, ¬ X^(n+1) ∣ f i → f i = P) :
    Starts n (∑ i, f i) := by
  classical
  let S := univ.filter fun i => f i = P
  have hs : 0 < S.card := by
    obtain ⟨i,hi⟩ := hi
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have he : ∑ i ∈ S, f i = C (S.card : ℂ) * P := by
    rw [sum_congr (s₂:=S) (g:=fun _ => P) rfl (fun _ hi => (mem_filter.mp hi).2),
      sum_const,nsmul_eq_mul,map_natCast]
  have hc : Starts n (∑ i ∈ S, f i) := by
    rw [he]
    have h : Starts 0 (C (S.card : ℂ)) := starts_zero (by simpa using hs.ne')
    simpa using h.mul hP
  apply hc.perturb
  rw [← sum_sdiff (subset_univ S),add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  by_contra hn
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hf i hn⟩)

end FQHEResearch.PairedH03.Graph
