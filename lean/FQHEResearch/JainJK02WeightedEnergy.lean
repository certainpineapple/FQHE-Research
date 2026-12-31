import FQHEResearch.JainJK02WeightedLower

open scoped BigOperators
namespace FQHEResearch.JainJK02WeightedEnergy
open JainJK02WeightedLower JainJK02AngularChannels JainA02PhysicalH0 JainA02PhysicalHilbert

theorem weightedLower_energy_zero_iff {N M : ℕ} (p : ℕ) (V : ℕ→ℕ→ℝ)
    (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a) (x : H N M) :
    (@inner ℂ _ _ x (weightedLower p V x)).re=0 ↔ H0 p (fun _=>1) x=0 := by
  have h1 : ∀ j:ℕ,2≤j→j≤5→(0:ℝ)<(fun _ : ℕ=>1) j := by intros; norm_num
  rw [H0_zero_iff p _ h1]
  constructor
  · intro hx S hS
    apply (lowProjector_channel_iff S (cutoff p S.card) x).mpr
    intro a ha
    have he:=weightedLower_expectation p V x
    rw [hx] at he
    have hn (T : Finset (Fin (N+1))) (hT : T∈activeClusters N)
        (b : ℕ) (hb : b∈Finset.range (cutoff p T.card)) :
        0≤V T.card b*‖angularChannelProj T b x‖^2 := by
      have hs:2≤T.card∧T.card≤5:=(Finset.mem_filter.mp hT).2
      exact mul_nonneg (hV _ hs.1 hs.2 _ (Finset.mem_range.mp hb)).le (sq_nonneg _)
    have h_outer := Finset.single_le_sum
      (fun T hT=>Finset.sum_nonneg (hn T hT)) hS
    rw [← he] at h_outer
    have h_inner := Finset.single_le_sum (hn S hS) (Finset.mem_range.mpr ha)
    have hz : V S.card a*‖angularChannelProj S a x‖^2=0 :=
      le_antisymm (h_inner.trans h_outer) (hn S hS a (Finset.mem_range.mpr ha))
    have hs:2≤S.card∧S.card≤5:=(Finset.mem_filter.mp hS).2
    exact norm_eq_zero.mp (pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (hV _ hs.1 hs.2 _ ha).ne'))
  · intro h
    have hz : H0 p (fun _=>1) x=0 := (H0_zero_iff p _ h1 x).mpr h
    rw [(weightedLower_zero_iff p V hV x).mpr hz,inner_zero_right,Complex.zero_re]

end FQHEResearch.JainJK02WeightedEnergy
