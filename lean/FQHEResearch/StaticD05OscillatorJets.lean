import FQHEResearch.StaticD05Oscillator

/-! On the small-p channels at most three unnormalized relative
derivatives precede evaluation at the center. -/

namespace FQHEResearch.StaticD05.Four
open StaticD03.Plane MvPolynomial
noncomputable section

variable {e : Fin 6} {f : P 4} {F G : Wave 4} {p k : ℕ}

theorem diff_order (h : line e^(k+1) ∣ f) : line e^k ∣ diff e f :=
  dvd_sub (lower_order _ h) (lower_order _ h)

theorem mid_zero (h : line e ∣ f) : mid e f = 0 := by
  obtain ⟨q,rfl⟩ := h
  change center e _ = _
  rw [map_mul,center_line,zero_mul]

theorem hol_zero {L : Read} (hp : p = 1 ∨ p = 2) (h : line e ^ p ∣ L F) :
    hol p e L F = 0 := by
  rcases hp with rfl | rfl
  · rw [pow_one] at h
    exact mid_zero h
  · exact mid_zero (by simpa using diff_order (k := 1) h)

theorem row_zero (hp : p = 1 ∨ p = 2) (h : ∀ s, line e ^ (p+3) ∣ F s)
    (s : Pattern 4) (i : Fin 4) : row p e s i F = 0 := by
  have ht (a b : Bool) (k : ℕ) (hk : k ≤ p+3) : line e^k ∣ get e s a b F :=
    (pow_dvd_pow _ hk).trans (h _)
  have hm (k) (hk : k ≤ p+3) : line e^k ∣ mix e s F := dvd_sub (ht _ _ _ hk) (ht _ _ _ hk)
  have hg : line e^p ∣ ground e s F := by
    simp only [ground,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      ← C_mul']
    exact dvd_sub (dvd_sub (ht _ _ _ (by omega)) (dvd_mul_of_dvd_right
      (diff_order (hm _ (by omega))) _)) (dvd_mul_of_dvd_right
      (diff_order (diff_order (ht _ _ _ (by omega)))) _)
  fin_cases i
  · exact hol_zero hp hg
  · exact hol_zero (L := get e s false true + get e s true false) hp
      (dvd_add (ht _ _ _ (by omega)) (ht _ _ _ (by omega)))
  · exact hol_zero hp (ht true true _ (by omega))
  · have ha := dvd_add (hm 1 (by omega)) (diff_order (ht true true 2 (by omega)))
    rw [pow_one] at ha
    exact mid_zero ha

theorem cost_congr (hp : p = 1 ∨ p = 2) (h : ∀ s, line e^(p+3) ∣ F s-G s) (M : ℕ) :
    cost p M e F = cost p M e G := by
  apply Finset.sum_congr rfl
  intro a _
  have he := row_zero (F := F-G) hp h a.1 a.2
  rw [map_sub,sub_eq_zero] at he
  simp only [output,LinearMap.comp_apply,he]

end
end FQHEResearch.StaticD05.Four
