import FQHEResearch.LaughlinE04Element
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open Module
variable {n u L r m d : ℕ}

def vector (m L r : ℕ) (t : Rect n u d) := readout n m L (gRow n r (rows t))

theorem vanish_rows (hn : 0 < n) (hm : m+1 = 2*r) (hL : L = u + r*(n-1))
    (F : Window n m L →ₗ[ℝ] ℝ) (hF : ∀ t : Rect n u d, F (vector m L r t) = 0)
    (e : Fin n → ℕ) (he : ∑ i, e i = d) :
    F (readout n m L (gRow n r e)) = 0 := by
  by_cases h : ∀ i, e i ≤ u
  · obtain ⟨t,σ,hσ⟩ := sort_rows e h he
    have H := hF t
    simp only [vector, hσ, gRow, Function.comp_apply] at H
    rw [Equiv.prod_comp σ (fun i => g n r (e i))] at H
    exact H
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    rw [gRow, map_prod, prod_eq_zero (mem_univ i) (cutoff hn hm (by omega)), map_zero]

theorem span_window (hn : 0 < n) (hm : m+1 = 2*r) (hL : L = u + r*(n-1)) :
    (space n d).map (readout n m L).toLinearMap =
      Submodule.span ℝ (Set.range (vector (n := n) (u := u) (d := d) m L r)) := by
  apply le_antisymm
  · rintro x ⟨p,hp,rfl⟩
    apply by_dual
    intro F hF
    have hz (t : Rect n u d) := hF (vector m L r t)
      (Submodule.subset_span (Set.mem_range_self t))
    let f := F.comp (readout n m L).toLinearMap
    have H := annihilate_ps f (by omega : 0 < r) (vanish_rows hn hm hL F hz)
    exact ps_span H hp
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact ⟨_, gRow_mem t, rfl⟩

theorem vector_independent (hn : 0 < n) (hm : m+1 = 2*r) (hL : L = u + r*(n-1)) :
    LinearIndependent ℝ (vector (n := n) (u := u) (d := d) m L r) := by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  have hi := eRow_independent (d := d) hm hL.ge
  rw [← finrank_span_eq_card hi]
  haveI := Module.Finite.span_of_finite ℝ (Set.finite_range
    (vector (n := n) (u := u) (d := d) m L r))
  apply Submodule.finrank_mono
  rw [← span_window hn hm hL]
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  exact ⟨_, eRow_mem t, rfl⟩

/-- Exact dimension of the truncated symmetric multiples in degree d. -/
theorem window_finrank (hn : 0 < n) (hm : m+1 = 2*r) (hL : L = u + r*(n-1)) :
    finrank ℝ ((space n d).map (readout n m L).toLinearMap) = Fintype.card (Rect n u d) := by
  rw [span_window hn hm hL]
  exact finrank_span_eq_card (vector_independent hn hm hL)

end FQHEResearch.LaughlinE04
