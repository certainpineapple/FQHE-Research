import FQHEResearch.LaughlinE04Special
import FQHEResearch.LaughlinE04Descent

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open PowerSeries
variable {a b m L M r u v : ℕ}

def coordinates (a m L : ℕ) (i : Fin a) : Window a m L :=
  readout a m L (MvPolynomial.X i)

lemma read_ps (a m L : ℕ) (w) :
    readout a m L (ps a w) = pw (coordinates a m L) w := by
  have h := word_map (readout a m L).toRingHom
    (powers (MvPolynomial.X : Fin a → P a)) w
  simpa [ps, pw, powers, coordinates, map_sum] using h

theorem cap_coordinates (ha : 0 < a) (hm : m+1 = 2*r) (hL : L = u + r*(a-1)) :
    Capped (complete (coordinates a m L) r) u := by
  intro k hk
  rw [complete_expansion]
  have hz := cutoff ha hm (show L < k + r*(a-1) by omega)
  rw [g, complete_expansion] at hz
  change (readout a m L).toLinearMap _ = 0 at hz
  rw [map_moment] at hz
  refine Eq.trans ?_ hz
  exact moment_congr _ _ fun w _ => (read_ps a m L w).symm

lemma complete_pred (x : Fin a → Window a m L) (hr : 0 < r) :
    complete x (r-1) = elementary x * complete x r := by
  rw [elementary, complete, complete, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  conv_rhs => rw [← Nat.succ_pred_eq_of_pos hr, pow_succ', ← mul_assoc, forward_back, one_mul]
  rw [Nat.pred_eq_sub_one]

lemma over_area (ha : 0 < a) (hm : m+1 = 2*r) (hL : L = u + r*(a-1)) {d : ℕ}
    (hd : a*u < d) (w) (hw : wt w = d) : pw (coordinates a m L) w = 0 := by
  rw [← read_ps]
  have hz : readout a m L (ps a w) ∈ (space a d).map (readout a m L).toLinearMap :=
    ⟨_,ps_mem a w hw,rfl⟩
  rw [span_window ha hm hL] at hz
  haveI : IsEmpty (Rect a u d) := ⟨fun t => (not_le_of_lt hd) (rectangle_area t)⟩
  have he : Set.range (vector (n := a) (u := u) (d := d) m L r) = ∅ := by
    ext y; simp [Set.mem_range]
  rw [he, Submodule.span_empty, Submodule.mem_bot] at hz
  exact hz

lemma cap_power (ha : 0 < a) (hm : m+1 = 2*r) (hL : L = u + r*(a-1))
    (hv : a*u ≤ v ∨ a*(r*(r-1)) ≤ v) :
    Capped (elementary (coordinates a m L) ^ (r*(r-1))) v := by
  rcases hv with h|h
  · intro j hj
    rw [elementary_expansion]
    exact moment_zero _ _ fun w hw => over_area ha hm hL (h.trans_lt hj) w hw
  · exact ((cap_elementary _).pow _).mono h

end FQHEResearch.LaughlinE04
