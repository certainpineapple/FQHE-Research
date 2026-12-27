import FQHEResearch.LaughlinE04Matrix

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open Matrix Module
variable {a b m r L M u d flux : ℕ}

theorem spectral_rank (h : Polar a b m r L M) (ha : 0 < a) (hL : L = u + r*(a-1))
    (hA : L ≤ flux) (hB : M ≤ flux) (d : ℕ) :
    (spectral a b m L M d flux).rank = Fintype.card (Rect a u d) := by
  rw [rank_eq_finrank_span_cols, spectral_span h ha hL hB, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (slater_injective h.odd hA)]
  exact window_finrank ha h.odd hL

theorem spectral_zero (h : Polar a b m r L M) (ha : 0 < a)
    (hu : L < r*(a-1)) (d flux : ℕ) : spectral a b m L M d flux = 0 := by
  have hc := cutoff ha h.odd (k := 0) (by omega : L < 0 + r*(a-1))
  have he : g a r 0 = 1 := by
    rw [g, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (flow_complete _ _).1
  rw [he, map_one] at hc
  have hz (w : List ℕ) : state a m L w = 0 := by
    rw [← one_mul (state a m L w), hc, zero_mul]
  ext I J
  apply moment_zero
  intro w _
  simp [atom, hz]

lemma constant_survives (hm : m+1 = 2*r) (hu : r*(a-1) ≤ L) :
    readout a m L 1 ≠ 0 := by
  intro hz
  apply one_ne_zero (α := P a)
  apply readout_injective_box hm (u := 0) (by omega) _ _ hz
  intro e he
  have he' : e = 0 := by
    by_contra h
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one, h, Ne.symm h] at he
  subst e
  intro i
  simp

lemma empty_atom_ne (hm : m+1 = 2*r) (hu : r*(a-1) ≤ L) (hf : L ≤ flux) :
    atom a m L 0 flux [] ≠ 0 := by
  intro hz
  let x : packet a m L 0 := ⟨_, state_mem a m L (w := []) rfl⟩
  have he : x = 0 := slater_injective hm hf (by rw [map_zero]; exact hz)
  exact constant_survives hm hu (congrArg Subtype.val he)

/-- Only the empty word contributes in the zero shift block. -/
theorem root_rank (hm : m+1 = 2*r) (hu : r*(a-1) ≤ L) (hv : r*(b-1) ≤ M)
    (hA : L ≤ flux) (hB : M ≤ flux) :
    (spectral a b m L M 0 flux).rank = 1 := by
  have ha := empty_atom_ne hm hu hA
  have hb := empty_atom_ne hm hv hB
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
  let x := atom a m L 0 flux []
  let y := atom b m M 0 flux []
  have hc (i) : (spectral a b m L M 0 flux).col i = y i • x := by
    rw [spectral_col, moment]
  have he : Submodule.span ℝ (Set.range (spectral a b m L M 0 flux).col) =
      Submodule.span ℝ {x} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      have hy : y j ≠ 0 := hj
      apply (Submodule.smul_mem_iff _ hy).mp
      rw [← hc]
      exact Submodule.subset_span (Set.mem_range_self j)
  rw [rank_eq_finrank_span_cols, he]
  exact finrank_span_singleton ha

end FQHEResearch.LaughlinE04
