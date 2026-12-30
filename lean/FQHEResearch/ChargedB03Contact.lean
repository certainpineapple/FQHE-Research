import FQHEResearch.ChargedB03Leading

/-! B.24 from the labelled six-particle tests on the leading
polynomial. Continuation through all spectator collisions takes
place before the last singleton substitutions. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02FiveShiftFactors JainA02RelativeIdeal
open JainA02CompactEq14 JainA02Eq15Product JainA02PhysicalDelta

variable {k s h m : ℕ} {T : RPoly k s}

def Matches (m : ℕ) (T : RPoly k s) : Prop :=
  ∀ (q : Sites k s) (z : Point k s), q.joined z →
    ∃ S : P 5, Six.Seed S ∧ Six.test (m+1) (Delta 5 ^ m * S) = 0 ∧
      ∀ w : Fin 3 → ℂ, eval w (Six.fuse S) =
        (line z (q.velocity 0 (w 0) (w 1) (w 2)) (Eq14GroupedFactor k s*T)).coeff 18

theorem Matches.jet (H : Matches m T) (L : Layer h T) {q : Sites k s}
    {z : Point k s} (hz : q.joined z) {R : RPoly k s}
    (hR : Eq14GroupedFactor k s = q.inside * R) (hr : eval z R ≠ 0) :
    Polynomial.X^3 ∣ line z (q.velocity 0 1 0 0) T +
      Polynomial.C (gamma (m+1):ℂ) * line z (q.velocity 0 1 0 1) T := by
  obtain ⟨S,hS,ht,hf⟩ := H q z hz
  obtain ⟨A,B,hT⟩ := Sites.jet L hz
  have he := hS.identity m _ _ (Sites.leading hz hR hf hT) ht
  have hab : A + (gamma (m+1):ℂ)*(A+B) = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination he
  obtain ⟨a0,a1,a2⟩ := hT 1 0 0
  obtain ⟨b0,b1,b2⟩ := hT 1 0 1
  apply Polynomial.X_pow_dvd_iff.mpr
  intro r hr'
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul]
  interval_cases r <;> simp [a0,a1,a2,b0,b1,b2,hab]

theorem Matches.order (H : Matches m T) (L : Layer h T) (q : Sites k s) :
    (X (.inl q.j) - X (.inl q.i))^3 ∣ q.compare (gamma (m+1)) T := by
  obtain ⟨R,hR,he⟩ := q.factor
  have hn : rename (collapseAny (.inl q.i) (.inl q.j)) (rename (q.mark q.i) R) ≠ 0 := by
    rw [rename_rename]
    exact hR
  apply test_line (fun h => q.ij (Sum.inl.inj h)) hn
  intro z hz hr
  rw [eval_rename] at hr
  have ht := H.jet L (q.mark_joined z hz) he hr
  rw [Sites.compare,map_add,map_mul,line_rename,line_rename,← q.join_mark z hz,
    q.mark_velocity,q.mark_velocity,if_neg q.ij,if_pos rfl]
  convert ht using 2
  simp [line]

theorem Matches.exchange (H : Matches m T) (L : Layer h T) :
    Exchange (gamma (m+1)) T := by
  intro a u j hij hu
  obtain ⟨t,ht,htu⟩ := other_mark (t:=u) hu
  let q : Sites k s := ⟨a u,j,t,u,hij,htu⟩
  obtain ⟨P,hP⟩ := H.order L q
  have he := q.place_compare (gamma (m+1)) T (a:=a) ht rfl
  rw [← he]
  apply reverse_dvd
  exact ⟨place a P,by rw [place,hP,map_mul,map_pow,map_sub,rename_X,rename_X]; rfl⟩

end FQHEResearch.SingleHole
