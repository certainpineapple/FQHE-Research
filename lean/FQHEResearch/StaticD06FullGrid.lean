import FQHEResearch.StaticD06Reconstruct
import FQHEResearch.StaticD06Reduction

/-! No degree cutoff is imposed on the individual single-pair energies.
Only their excess is supported in the matching bands. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 MvPolynomial
noncomputable section

theorem coefficient_parity {p M : ℕ} {f : P 4} (hp : 3 ≤ p) (hf : Physical p f)
    {t : I} {a : Degrees} (ha : a ∈ grid M) (hn : coefficient M t f a ≠ 0) :
    a.1%2 = (p-1)%2 ∧ a.2%2 = (p-1)%2 := by
  let q := p + 2*M
  have hq : (q-1)%2 = (p-1)%2 := by unfold q; omega
  have hs : Physical q f := by
    intro i j hij
    have he := congrArg (C : ℂ →+* P 4) (phase_eq.mpr hq)
    simp only [phase,map_pow,map_neg,map_one] at he
    rw [he]
    exact hf i j hij
  have hr : (t,a) ∈ slots q := by
    have ht := mem_grid.mp ha
    exact mem_slots.mpr (by unfold cutoff q; omega)
  have hne : analyze q M f (t,a) ≠ 0 := by rw [analyze,if_pos hr]; exact hn
  simpa only [hq] using (analyze_covariant hs M).parities hne

def gridExtra (p M : ℕ) (f : P 4) (t : I) :=
  ∑ a ∈ grid M, localExcess p a.1 a.2 (coefficient M t f a)

def internal (p : ℕ) : Finset Degrees := grid (cutoff p)

theorem outside {p : ℕ} {a : Degrees} (h : a ∉ internal p) (z : ℂ) :
    localExcess p a.1 a.2 z = 0 := by
  rw [internal,mem_grid,cutoff] at h
  by_cases hk : p ≤ a.2
  · exact local_cutoff _ hk z
  rw [local_swap,local_cutoff _ (by omega : p ≤ a.1)]

theorem gridExtra_eq {p M : ℕ} (hm : cutoff p ≤ M) (f : P 4) (t : I) :
    gridExtra p M f t =
      ∑ a ∈ internal p, localExcess p a.1 a.2 (analyze p M f (t,a)) := by
  have hs : internal p ⊆ grid M := fun _ h => mem_grid.mpr ((mem_grid.mp h).trans hm)
  unfold gridExtra
  rw [← Finset.sum_subset hs (fun a _ ha => outside ha (coefficient M t f a))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [analyze,if_pos (show (t,a) ∈ slots p from mem_slots.mpr (mem_grid.mp ha))]
  rfl

theorem sum_gridExtra {p M : ℕ} (hm : cutoff p ≤ M) (f : P 4) :
    (∑ t, gridExtra p M f t) = separated p M f := by
  simp_rw [gridExtra_eq hm]
  have hs : slots p = Finset.univ ×ˢ internal p := by
    ext ⟨t,a,b⟩
    simp [mem_slots,internal,mem_grid]
  rw [separated,bandEnergy,hs,Finset.sum_product]

end
end FQHEResearch.StaticD06
