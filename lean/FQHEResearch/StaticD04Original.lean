import FQHEResearch.StaticD04AllPWidthBounded
import FQHEResearch.StaticD04FourExactLiminf
import FQHEResearch.StaticD04TKWidth200
import FQHEResearch.StaticD03Difference
import FQHEResearch.StaticD06Small
import FQHEResearch.StaticD06TwoNinths

namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD04 Filter
open scoped Topology StaticD04
noncomputable section

/-- The shifted Rayleigh operator norm, on exactly the unit physical sector
used in the definition of the original connected spectral width. -/
def shiftedConnectedRadius (s p M : ℕ) (c : ℝ) : ℝ :=
  sSup ((fun x=>|connected p M x-c|) '' units s p M)

theorem d04_scalar_shift_half_width {s p M : ℕ} (hS : (units s p M).Nonempty) (c : ℝ) :
    width s p M/2≤shiftedConnectedRadius s p M c := by
  let R := shiftedConnectedRadius s p M c
  let B := ∑ I∈subsets s,allUnitRestrictedBound p I
  have hb : BddAbove ((fun x=>|connected p M x-c|) '' units s p M) := by
    refine ⟨B+|c|,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have H := abs_sub_le (connected p M x) 0 c
    rw [sub_zero,zero_sub,abs_neg] at H
    exact H.trans (add_le_add_right (all_connected_unit_abs_bound hx) _)
  have hR (x : P s) (hx : x∈units s p M) : |connected p M x-c|≤R :=
    le_csSup hb ⟨x,hx,rfl⟩
  have hs := hS.image (connected p M)
  have hU : sSup ((connected p M) '' units s p M)≤c+R := by
    apply csSup_le hs
    rintro _ ⟨x,hx,rfl⟩
    have H := (abs_le.mp (hR x hx)).2
    linarith
  have hL : c-R≤sInf ((connected p M) '' units s p M) := by
    apply le_csInf hs
    rintro _ ⟨x,hx,rfl⟩
    have H := (abs_le.mp (hR x hx)).1
    linarith
  unfold width diameter
  linarith

theorem d04_five_delta_eq_pole (p : ℕ) :
    Chart.deltaP (p-1)=Sphere.deltaAt (p-1) := by
  unfold Sphere.deltaAt
  split_ifs with h
  · rw [h,ChartBinding.tk_general_delta_fraction,TK.exact_difference]
    norm_num [StaticD07.tkGapQ]
  · rfl

theorem d04_original_five {p : ℕ} (hp : 1≤p) :
    0<Sphere.deltaAt (p-1) ∧
      ∀ ε : ℝ,0<ε→∀ᶠ M : ℕ in atTop,
        Sphere.deltaAt (p-1)-ε<width 5 p M := by
  rw [← d04_five_delta_eq_pole]
  exact ⟨Chart.deltaP_pos _,fun _ hε=>d04_five_exact_strict_liminf hp hε⟩

theorem d04_original_four {p : ℕ} (hp : 3≤p) :
    0<ChartBinding.fourDelta (p-3) ∧
      ∀ ε : ℝ,0<ε→∀ᶠ M : ℕ in atTop,
        ChartBinding.fourDelta (p-3)-ε<width 4 p M :=
  ⟨d04_four_exact_positive hp,fun _ hε=>d04_four_exact_liminf hp hε⟩

theorem d04_original_four_three : ChartBinding.fourDelta 0=2917/64099 := by
  have h := ChartBinding.four_delta_eq_d06 (p:=3) (by decide)
  norm_num at h
  rw [h,StaticD06.window_3_1.2.2.1]
  norm_num [StaticD06.scale, Nat.factorial]

theorem d04_original_four_four : ChartBinding.fourDelta 1=5453/217646 := by
  have h := ChartBinding.four_delta_eq_d06 (p:=4) (by decide)
  norm_num at h
  rw [h,StaticD06.two_ninths_mixed]
  norm_num [StaticD06.scale,Nat.factorial]

theorem d04_original_tk {M : ℕ} (hM : 200≤M) :
    (5787/100000:ℝ)<width 5 2 M := tk_width_200_original hM

end
end FQHEResearch.StaticD05.Sector
