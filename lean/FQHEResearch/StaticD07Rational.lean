import FQHEResearch.StaticD07Arithmetic
import FQHEResearch.StaticD07Termination

/-! Exact rational comparisons coincide with the real estimates. -/

namespace FQHEResearch.StaticD07
open Filter Topology

theorem checkQ_iff (ρ b A B δ : ℚ) (D L g n : ℕ) :
    checkQ ρ b A B δ D L g n ↔ Gate ρ b A B δ D L g n := by
  have hg : Gate ρ b A B δ D L g n ↔ D+L < n ∧ etaRatio ρ D n < 1 ∧
      tauRatio b D L n < 1 ∧ a ρ D g n ≤ 1/2 ∧
      Test A B δ (a ρ D g n) (y b D L g n) :=
    ⟨fun h => ⟨h.size,h.eta_lt,h.tau_lt,h.small,h.test⟩,
      fun ⟨hn,h₁,h₂,h₃,h₄⟩ => ⟨hn,h₁,h₂,h₃,h₄⟩⟩
  rw [hg]
  unfold checkQ etaRatio tauRatio Test remainder a y
  simp only [← cast_growthQ, ← cast_etaQ, ← cast_tauQ]
  norm_cast
  rw [← show ((1/2:ℚ):ℝ) = 1/2 by norm_num]
  norm_cast

theorem rational_search (ρ b A B δ : ℚ) (D L g m : ℕ)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ n ≥ m, checkQ ρ b A B δ D L g n := by
  have h := eventually_gate (ρ := (ρ:ℝ)) (b := (b:ℝ)) (A := (A:ℝ)) (B := (B:ℝ))
    (δ := (δ:ℝ)) D L g (by exact_mod_cast hρ) (by exact_mod_cast hρ')
    (by exact_mod_cast hb) (by exact_mod_cast hb') (by exact_mod_cast hA)
    (by exact_mod_cast hB) (by exact_mod_cast hδ)
  obtain ⟨n,hn,hg⟩ := ((eventually_ge_atTop m).and h).exists
  exact ⟨n,hn,(checkQ_iff _ _ _ _ _ _ _ _ _).mpr hg⟩

end FQHEResearch.StaticD07
