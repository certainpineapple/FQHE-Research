import FQHEResearch.StaticD03Join
import FQHEResearch.StaticD03WaveDegree

/-! Genuine trimer positivity for every independent family of Slaters
or permanents in the required two-level sector. -/

namespace FQHEResearch.StaticD03.Chart
open Plane Filter Topology
noncomputable section

variable {n l d : ℕ} {ι : Type} [Fintype ι] {i j : Fin (n+1)}

theorem reverse_vanish (h : i ≠ j) (f : P (n+1)) (hz : Vanish j i d f) :
    Vanish i j d f := by
  rw [vanish_iff i j h]
  rw [vanish_iff j i h.symm] at hz
  rw [show JainDifferencePrime.difference (R := ℂ) j i =
    -JainDifferencePrime.difference i j by unfold JainDifferencePrime.difference; ring,
    neg_pow] at hz
  exact dvd_of_mul_left_dvd hz

theorem reverse_pair (h : i ≠ j) (F : Wave (n+1)) (hz : PairZero l F j i) :
    PairZero l F i j := by
  intro b
  have H := hz b
  rw [Equiv.swap_comm j i] at H
  by_cases he : b i = b j
  · rw [if_pos he.symm] at H
    rw [if_pos he]
    exact reverse_vanish h _ H
  · rw [if_neg (Ne.symm he)] at H
    rw [if_neg he]
    exact ⟨reverse_vanish h _ H.1, reverse_vanish h _ H.2⟩

theorem energy_zero (u : ι → Word (n+1)) (x : ι → ℝ) (hz : energy (l+1) u 0 x = 0) :
    Zero l (wave (l+1) u x) := by
  have hh := (energy_kernel _ _ _).mp hz
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact pair_of_row _ _ h (hh _)
  · exact reverse_pair hij _ (pair_of_row _ _ h (hh _))

theorem energy_zero_iff (u : ι → Word (n+1)) (x : ι → ℝ) :
    energy (l+1) u 0 x = 0 ↔ Zero l (wave (l+1) u x) := by
  refine ⟨energy_zero u x, fun hz => ?_⟩
  apply (energy_kernel _ _ _).mpr
  rintro ⟨⟨i,j⟩,hij⟩ v
  exact row_of_pair _ _ hij (hz i j hij.ne) v

theorem energy_nonneg {s : ℕ} (p : ℕ) (u : ι → Word s) (x : ι → ℝ) :
    0 ≤ energy p u 0 x := by
  have ht : Tendsto (fun n : ℕ => ((1:ℝ)/n,x)) atTop (𝓝 (0,x)) :=
    tendsto_one_div_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
  exact ge_of_tendsto ((energy_regular p u x).tendsto.comp ht)
    ((good_entry p s ι u).mono fun _ h => h x)

theorem trimer_strict (u : ι → Word 3) (hu : ∀ i, Weight (3*l) (u i))
    (hs : Separated l u) : Strict (energy (l+1) u 0) := by
  intro x hx
  have hi := independent hs
  apply lt_of_le_of_ne (energy_nonneg _ _ _)
  intro hz
  exact hx (hi ((trimer_zero (wave_statistics _ _ _) (wave_degree _ _ hu x)
    (energy_zero _ _ hz.symm)).trans (wave_zero _ _).symm))

theorem dimer_strict (u : ι → Word 2) (hu : ∀ i, Weight l (u i))
    (hs : Separated (l+2) u) : Strict (energy (l+2+1) u 0) := by
  intro x hx
  apply lt_of_le_of_ne (energy_nonneg _ _ _)
  intro hz
  exact hx (independent hs ((dimer_zero (wave_statistics _ _ _) (wave_degree _ _ hu x)
    (energy_zero _ _ hz.symm)).trans (wave_zero _ _).symm))

end
end FQHEResearch.StaticD03.Chart