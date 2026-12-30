import FQHEResearch.ChargedC01Limit

/-! The weights, list of terms and individual shell thresholds can
vary independently. The ratio uses the actual two-level image. -/

open Filter
namespace FQHEResearch.ChargedC01
open ManyHoles JainA05Eigenspace JainA06

variable {p : ℕ} (hp : 1 ≤ p) (h : ℕ)

theorem distinctCount_eq (s h : ℕ) :
    distinctCount s h =
      ∑ r ∈ Finset.range (min (min s (mu s h)) (min h (N s h))+1),
        s.choose r * (N s h+h-2*r).choose (h-r) := by
  unfold distinctCount
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro r hr hr'
  rw [Finset.mem_range] at hr hr'
  unfold mu N q at hr'
  rw [Nat.choose_eq_zero_of_lt (by omega : s < r),zero_mul]

theorem positive_bound (s : ℕ) {J : Type} [Fintype J] (L : J → Term (flux s h p))
    (had : ∀ i, Admissible hp (L i).dir) (g : J → ℝ) (hg : ∀ i, 0 < g i) :
    distinctCount s h ≤ Module.finrank ℂ (sector (m:=q s h) p (hamiltonian L g) 0) := by
  rw [← common_eq_sector L g hg]
  exact common_bound _ _ hp L had

variable {I : ℕ → Type} (L : ∀ s, I s → Term (flux s h p))

theorem common_liminf (had : ∀ᶠ s in atTop, ∀ i, Admissible hp (L s i).dir) :
    ENNReal.ofReal ((3/2:ℝ)^h) ≤ liminf (fun s => ENNReal.ofReal
      ((Module.finrank ℂ (common (L s) (q s h) p) : ℝ) /
        Module.finrank ℂ (CF s h p))) atTop :=
  liminf_bound hp h (fun s => Module.finrank ℂ (common (L s) (q s h) p))
    (had.mono fun s hs => common_bound _ _ hp (L s) hs)

theorem positive_liminf [∀ s, Fintype (I s)] (g : ∀ s, I s → ℝ)
    (hg : ∀ s i, 0 < g s i)
    (had : ∀ᶠ s in atTop, ∀ i, Admissible hp (L s i).dir) :
    ENNReal.ofReal ((3/2:ℝ)^h) ≤ liminf (fun s => ENNReal.ofReal
      ((Module.finrank ℂ (sector (m:=q s h) p (hamiltonian (L s) (g s)) 0) : ℝ) /
        Module.finrank ℂ (CF s h p))) atTop :=
  liminf_bound hp h (fun s =>
    Module.finrank ℂ (sector (m:=q s h) p (hamiltonian (L s) (g s)) 0))
    (had.mono fun s hs => positive_bound hp h s (L s) hs (g s) (hg s))

end FQHEResearch.ChargedC01
