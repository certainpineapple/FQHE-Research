import FQHEResearch.ChargedC01Positive
import FQHEResearch.ChargedC02Counts
import FQHEResearch.ChargedB07Counts

/-! (B.57). The double-pole detectors supply the extra s directions
beyond the distinct-pole count. We only need independence in the
electronic space, without a claim about the full pair filtration. -/

namespace FQHEResearch.ChargedC01
open ManyHoles JainA02RelativeIdeal JainA02FluxBasis JainA05LocalRows
open JainA05Eigenspace JainA06

variable {p n : ℕ} (hp : 1 ≤ p) (hn : 4 ≤ n)

include hp hn

theorem two_W :
    (9*n^2-11*n+8)/2 ≤ Module.finrank ℂ (W (n-3) 2 p) := by
  have he := ChargedC02.two_count (n-3) hp
  rw [TwoHoles.count_two,show n-3+3 = n by omega,TwoHoles.visible_closed n (by omega)] at he
  exact he

theorem two_capped :
    (9*n^2-11*n+8)/2 ≤ Module.finrank ℂ
      (U (2*n-1) p ⊓ FluxSpace (2*n-1) (p*(2*n-1)+n-1) : Submodule ℂ (P (2*n-1))) := by
  have he := two_W hp hn
  have hq : q (n-3) 2 = 2*n-1 := by unfold q; omega
  have hf : flux (n-3) 2 p = p*(2*n-1)+n-1 := by rw [flux,hq,mu]; omega
  unfold W at he
  rw [hq,hf] at he
  exact he

variable {I : Type} (L : I → Term (p*(2*n-1)+n-1))

theorem two_common (had : ∀ i, Admissible hp (L i).dir) :
    (9*n^2-11*n+8)/2 ≤ Module.finrank ℂ (common L (2*n-1) p) :=
  (two_capped hp hn).trans (common_finrank L hp had)

theorem two_positive [Fintype I] (had : ∀ i, Admissible hp (L i).dir)
    (g : I → ℝ) (hg : ∀ i, 0 < g i) :
    (9*n^2-11*n+8)/2 ≤ Module.finrank ℂ
      (sector (m:=2*n-1) p (hamiltonian L g) 0) := by
  rw [← common_eq_sector L g hg]
  exact two_common hp hn L had

end FQHEResearch.ChargedC01
