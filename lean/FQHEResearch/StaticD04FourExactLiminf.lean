import FQHEResearch.StaticD04FourDeltaD06Binding
import FQHEResearch.StaticD04FiveExactLiminf

/-! Literal D04 four-body liminf from the independently proved
D06 exact parity limits. The mixed lower/upper dimer candidate
is admitted in both parity sectors, so the same original
fourDelta controls every sufficiently large integer M. -/
namespace FQHEResearch.StaticD05.Sector
open StaticD03 StaticD03.Plane StaticD04 Filter
open scoped Topology
noncomputable section

theorem d04_four_delta_le_prediction {p : ℕ} (hp : 3≤p) (ε : ℕ) :
    ChartBinding.fourDelta (p-3)≤StaticD06.prediction p ε := by
  rw [ChartBinding.four_delta_eq_d06 hp]
  have ha : (p-3,p-1)∈StaticD06.candidates p ε :=
    (StaticD06.mem_candidates hp).mpr (by unfold StaticD06.Allowed; omega)
  exact (StaticD06.prediction_finite hp ε).2 ⟨(p-3,p-1),ha,rfl⟩

theorem d04_four_exact_liminf {p : ℕ} (hp : 3≤p) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ChartBinding.fourDelta (p-3)-ε<width 4 p M := by
  let δ := ChartBinding.fourDelta (p-3)
  have h₀ : δ-ε<StaticD06.prediction p 0 :=
    (sub_lt_self δ hε).trans_le (d04_four_delta_le_prediction hp 0)
  have h₁ : δ-ε<StaticD06.prediction p 1 :=
    (sub_lt_self δ hε).trans_le (d04_four_delta_le_prediction hp 1)
  obtain ⟨N₀,a⟩ := eventually_atTop.1
    ((StaticD06.finite_pair_limits hp 0 (by decide : 0<2)).1.eventually (lt_mem_nhds h₀))
  obtain ⟨N₁,b⟩ := eventually_atTop.1
    ((StaticD06.finite_pair_limits hp 1 (by decide : 1<2)).1.eventually (lt_mem_nhds h₁))
  filter_upwards [eventually_ge_atTop (2*(N₀+N₁)+p)] with M hM
  rw [StaticD06.sector_width hp (by omega : p≤M)]
  rcases (show M=2*(M/2)+0 ∨ M=2*(M/2)+1 by omega) with he | he
  · rw [he]
    exact a (M/2) (by omega)
  rw [he]
  exact b (M/2) (by omega)

theorem d04_four_exact_positive {p : ℕ} (hp : 3≤p) :
    0<ChartBinding.fourDelta (p-3) := ChartBinding.four_delta_positive _

theorem d04_five_exact_strict_liminf {p : ℕ} (hp : 1≤p) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ M : ℕ in atTop, StaticD03.Chart.deltaP (p-1)-ε<width 5 p M := by
  filter_upwards [d04_five_exact_liminf hp (half_pos hε)] with M hM
  exact (show StaticD03.Chart.deltaP (p-1)-ε<StaticD03.Chart.deltaP (p-1)-ε/2 by linarith).trans_le hM

end
end FQHEResearch.StaticD05.Sector
