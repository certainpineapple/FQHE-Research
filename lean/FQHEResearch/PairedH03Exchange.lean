import FQHEResearch.PairedH03Response

/-! The two marked evaluations obey the contact congruence with complex
coefficients. In this normalization their sum of weights is 3t−2. -/

open MvPolynomial
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal JainA05PairMap JainA02GroupingShiftBridge SingleHole
open JainA02CompactEq14 JainA02FiveShiftFactors

variable {N k s : ℕ} {p : P N} {t : ℂ} {f : Fin (N+1) → Site k s}
  {T : RPoly k s} {q : SingleHole.Sites k s} {z : Point k s}

theorem contact_relation {A B a b c r : ℂ} (hr : r ≠ 0)
    (h : 4*(3*t-2)*a + (2-t)*b + t^2*c = 0)
    (he : ∀ x y, internal 1 x y * r * (A*1^2 + B*(1*x+1*y-2*x*y)) =
      rayA x y * a + rayB x y * b + rayC x y * c) :
    t*A + 2*(t-1)*(A+B) = 0 := by
  have hc := he 2 2
  have h₁ := he 2 3
  have h₂ := he 2 4
  norm_num [internal,rayA,rayB,rayC] at hc h₁ h₂
  have hzero : c = 0 := hc
  rw [hzero,mul_zero,add_zero] at h₁ h₂
  have ha : r*A = a + b/4 := by linear_combination 10/432 * h₁ - 7/6912 * h₂
  have hb : r*B = -b/2 := by linear_combination h₁ / 432 - h₂ / 6912
  apply mul_left_cancel₀ hr
  linear_combination (3*t-2)*ha + 2*(t-1)*hb + h/4 - t^2/4*hzero

theorem line_exchange (hp : Contact t p) (hf : Paired f)
    (hT : rename f p = Eq14GroupedFactor k s * T) (L : Reduced T)
    (hz : q.joined z) {R : RPoly k s}
    (hR : Eq14GroupedFactor k s = q.inside * R) (hr : eval z R ≠ 0) :
    Polynomial.X^3 ∣ Polynomial.C t * line z (q.velocity 0 1 0 0) T +
      Polynomial.C (2*(t-1)) * line z (q.velocity 0 1 0 1) T := by
  obtain ⟨a,b,c,h,he⟩ := response hp hf q hz
  obtain ⟨A,B,hj⟩ := L.jet hz
  have ht : t*A + 2*(t-1)*(A+B) = 0 := by
    apply contact_relation hr h
    intro x y
    obtain ⟨h0,h1,h2⟩ := hj 1 x y
    have he' := he x y
    rw [hT,hR,map_mul,map_mul,SingleHole.Sites.line_inside hz,coeff_lead _ _ h0 h1,
      h2,line_zero] at he'
    exact he'
  obtain ⟨ha0,ha1,ha2⟩ := hj 1 0 0
  obtain ⟨hb0,hb1,hb2⟩ := hj 1 0 1
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  interval_cases n <;> simp [ha0,ha1,ha2,hb0,hb1,hb2,ht]

theorem exchange (hp : Contact t p) (hf : Paired f)
    (hT : rename f p = Eq14GroupedFactor k s * T) (L : Reduced T)
    (q : SingleHole.Sites k s) :
    (X (.inl q.j) - X (.inl q.i))^3 ∣ C t * rename (q.mark q.i) T +
      C (2*(t-1)) * rename (q.mark q.j) T := by
  obtain ⟨R,hR,he⟩ := q.factor
  have hn : rename (collapseAny (.inl q.i) (.inl q.j)) (rename (q.mark q.i) R) ≠ 0 := by
    rw [rename_rename]
    exact hR
  apply test_line (fun h => q.ij (Sum.inl.inj h)) hn
  intro z hz hr
  rw [eval_rename] at hr
  have ht := line_exchange hp hf hT L (q.mark_joined z hz) he hr
  rw [map_add,map_mul,map_mul,line_rename,line_rename,← q.join_mark z hz,
    q.mark_velocity,q.mark_velocity,if_neg q.ij,if_pos rfl]
  simpa [line] using ht

end FQHEResearch.PairedH03
