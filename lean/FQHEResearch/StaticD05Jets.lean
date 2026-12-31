import FQHEResearch.StaticD05Contact

/-! A pair needs only the indicated guiding jet. Differentiation in
each of the two cyclotron operators costs at most one power. -/

namespace FQHEResearch.StaticD05
open StaticD01 StaticD03.Plane MvPolynomial
noncomputable section

variable {n p : ℕ} {i j : Fin n} {F G : Wave n}

theorem lower_order {u f : P n} (i : Fin n) (h : u^(p+1) ∣ f) :
    u^p ∣ pderiv i f := by
  obtain ⟨q,rfl⟩ := h
  rw [pderiv_mul, pderiv_pow, Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _)

theorem shifted_order (hne : i ≠ j) (z : Fin n → ℂ) {f : P n}
    (h : (X j - X i)^p ∣ f) : Polynomial.X^p ∣ atPair i j z f := by
  have he : atPair i j z (X j - X i) = 2 * Polynomial.X := by
    simp only [atPair, map_sub, eval₂Hom_X', point, if_neg hne.symm, if_pos rfl, if_true]
    ring
  have hd := map_dvd (atPair i j z) h
  rw [map_pow, he, mul_pow] at hd
  exact (dvd_mul_left _ _).trans hd

def Matches (i j : Fin n) (p : ℕ) (F G : Wave n) (s : Pattern n) : Prop :=
  (X j - X i)^p ∣ regular i j F s - regular i j G s ∧
  (X j - X i)^p ∣ leftBar i j F s - leftBar i j G s ∧
  (X j - X i)^p ∣ rightBar i j F s - rightBar i j G s ∧
  (X j - X i)^p ∣ F (setPair i j s true true) - G (setPair i j s true true)

theorem matches_of_guiding (h : ∀ s, (X j - X i)^(p+3) ∣ F s - G s) (s : Pattern n) :
    Matches i j p F G s := by
  have h₀ (s) : (X j - X i)^p ∣ F s - G s :=
    (pow_dvd_pow _ (by omega : p ≤ p+3)).trans (h s)
  have h₁ (k : Fin n) (s) : (X j - X i)^p ∣ pderiv k (F s - G s) :=
    lower_order k ((pow_dvd_pow _ (by omega : p+1 ≤ p+3)).trans (h s))
  have h₂ (s) : (X j - X i)^p ∣ pderiv i (pderiv j (F s - G s)) :=
    lower_order i (lower_order j ((pow_dvd_pow _ (Nat.le_succ (p+2))).trans (h s)))
  refine ⟨?_,?_,?_,h₀ _⟩
  · convert dvd_add (dvd_sub (dvd_sub (h₀ (setPair i j s false false))
      (h₁ i (setPair i j s true false))) (h₁ j (setPair i j s false true)))
      (h₂ (setPair i j s true true)) using 1
    simp only [regular,map_sub]; ring
  · convert dvd_sub (h₀ (setPair i j s true false)) (h₁ j (setPair i j s true true)) using 1
    simp only [leftBar,map_sub]; ring
  · convert dvd_sub (h₀ (setPair i j s false true)) (h₁ i (setPair i j s true true)) using 1
    simp only [rightBar,map_sub]; ring

theorem series_match (hne : i ≠ j) {s : Pattern n} (h : Matches i j p F G s)
    (z : Fin n → ℂ) : Polynomial.X^p ∣ series i j F s z - series i j G s z := by
  let A := StaticD01.Plane.c (star (z i)) - Polynomial.C Polynomial.X
  let B := StaticD01.Plane.c (star (z i)) + Polynomial.C Polynomial.X
  convert dvd_add (dvd_add (dvd_add (shifted_order hne z h.1)
    (dvd_mul_of_dvd_right (shifted_order hne z h.2.1) A))
    (dvd_mul_of_dvd_right (shifted_order hne z h.2.2.1) B))
    (dvd_mul_of_dvd_right (shifted_order hne z h.2.2.2) (A*B)) using 1
  simp only [series,A,B,map_sub]; ring

set_option maxHeartbeats 800000 in
theorem contact_match (hne : i ≠ j) (h : ∀ s, s i = false → s j = false → Matches i j p F G s) :
    contact i j p F = contact i j p G := by
  unfold contact
  apply congrArg ((planeWeight p / 2) * ·)
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
  split_ifs with hs
  · apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro u
    have he := Polynomial.X_pow_dvd_iff.mp (series_match hne (h s hs.1 hs.2.1)
      (gaussian i u)) o.val.1.val o.val.1.isLt
    rw [Polynomial.coeff_sub,sub_eq_zero] at he
    simp only [StaticD01.Plane.coeffAt,he]
  · rfl

theorem contact_congr (hne : i ≠ j) (h : ∀ s, (X j - X i)^(p+3) ∣ F s - G s) :
    contact i j p F = contact i j p G :=
  contact_match hne fun s _ _ => matches_of_guiding h s

end
end FQHEResearch.StaticD05
