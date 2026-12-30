import FQHEResearch.ChargedB03Exchange

/-! Clearing B.23 for three and four nearby marks. Two exchanges
with the same moving label force third order. When both occupancies
are two, transposition symmetry raises this to fourth order. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02CompactEq14

variable {k s h : ℕ} {T : RPoly k s} {a : Fin s → Fin k} {i j : Fin k} {γ : ℝ}

theorem Layer.two_equal (L : Layer h T) (hij : i ≠ j)
    (hi : 0 < occ a i) (he : occ a i = occ a j) :
    (X i - X j)^2 ∣ place a T := by
  obtain ⟨t,ht⟩ := marked hi
  have hz := L.five_place a t j (by rw [ht]; exact hij.symm)
  rw [ht] at hz
  exact generic_singleton_square j i hij.symm _ hz (L.swap_place he.symm)

theorem Exchange.two_zero (H : Exchange γ T) (L : Layer h T) (hij : i ≠ j)
    (hi : occ a i = 2) (hj : occ a j = 0) : (X i - X j)^2 ∣ place a T := by
  obtain ⟨t,ht⟩ := marked (show 0 < occ a i by omega)
  have ha := H a t j (by rw [ht]; exact hij) (by rw [ht,hi])
  rw [ht] at ha
  obtain ⟨h₁,h₂⟩ := occ_transfer ht hij
  have hb := L.two_equal (a:=Function.update a t j) hij (by omega) (by omega)
  exact (dvd_add_left (dvd_mul_of_dvd_right hb (C (γ:ℂ)))).mp
    ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans ha)

theorem Exchange.edge_order (H : Exchange γ T) (hg : 1 < γ) (L : Layer h T)
    (hij : i ≠ j) (hi : occ a i ≤ 2) (hj : occ a j ≤ occ a i) :
    (X i - X j)^(occ a i + occ a j) ∣ place a T := by
  by_cases h0 : occ a i = 0
  · simp [h0,show occ a j = 0 by omega]
  by_cases h1 : occ a i = 1
  · by_cases hj0 : occ a j = 0
    · obtain ⟨t,ht⟩ := marked (show 0 < occ a i by omega)
      have hz := L.five_place a t j (by rw [ht]; exact hij.symm)
      rw [ht] at hz
      rw [h1,hj0,add_zero,pow_one]
      exact diagonal_dvd hz
    rw [show occ a i + occ a j = 2 by omega]
    exact L.two_equal hij (by omega) (by omega)
  by_cases hj0 : occ a j = 0
  · rw [show occ a i + occ a j = 2 by omega]
    exact H.two_zero L hij (by omega) hj0
  have h3 := H.three (a:=a) hg hij (by omega) (by omega)
  by_cases he : occ a i = occ a j
  · rw [show occ a i + occ a j = 4 by omega]
    exact even_four hij (L.swap_place he) h3
  exact (pow_dvd_pow _ (by omega : occ a i + occ a j ≤ 3)).trans h3

theorem Exchange.clear (H : Exchange γ T) (hg : 1 < γ) (L : Layer h T)
    (a : Fin s → Fin k) (hm : ∀ i, occ a i ≤ 2) : denom a ∣ place a T := by
  apply denom_dvd
  intro i j hij
  rcases le_total (occ a j) (occ a i) with h|h
  · exact H.edge_order hg L hij (hm i) h
  rw [add_comm]
  exact reverse_dvd (H.edge_order hg L hij.symm (hm j) h)

end FQHEResearch.SingleHole
