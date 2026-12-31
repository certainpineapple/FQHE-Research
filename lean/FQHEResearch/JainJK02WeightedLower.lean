import FQHEResearch.JainJK02AngularChannels

open scoped BigOperators
namespace FQHEResearch.JainJK02WeightedLower
open JainJK02AngularChannels JainA02PhysicalH0 JainA02PhysicalHilbert

/-- Literal independently positive V_{k,a} (identical for
unordered groups of the same size) at the stated finite flux. -/
noncomputable def weightedLower {N M : ℕ} (p : ℕ) (V : ℕ→ℕ→ℝ) :
    H N M→ₗ[ℂ]H N M :=
  ∑ S∈activeClusters N, ∑ a∈Finset.range (cutoff p S.card),
    (V S.card a:ℂ)•angularChannelProj S a

theorem weightedLower_expectation {N M : ℕ} (p : ℕ) (V : ℕ→ℕ→ℝ) (x : H N M) :
    (@inner ℂ _ _ x (weightedLower p V x)).re=
      ∑ S∈activeClusters N, ∑ a∈Finset.range (cutoff p S.card),
        V S.card a*‖angularChannelProj S a x‖^2 := by
  unfold weightedLower
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,inner_smul_right,smul_eq_mul]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,angularChannelProj_expectation]

theorem weightedLower_zero_iff {N M : ℕ} (p : ℕ) (V : ℕ→ℕ→ℝ)
    (hV : ∀ j,2≤j→j≤5→∀ a<cutoff p j,0<V j a) (x : H N M) :
    weightedLower p V x=0 ↔ H0 p (fun _=>1) x=0 := by
  have h1 : ∀ j:ℕ,2≤j→j≤5→(0:ℝ)<(fun _ : ℕ=>1) j := by intros; norm_num
  rw [H0_zero_iff p _ h1]
  constructor
  · intro hx S hS
    apply (lowProjector_channel_iff S (cutoff p S.card) x).mpr
    intro a ha
    have he:=weightedLower_expectation p V x
    rw [hx,inner_zero_right,Complex.zero_re] at he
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
    unfold weightedLower
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
    apply Finset.sum_eq_zero
    intro S hS
    apply Finset.sum_eq_zero
    intro a ha
    rw [(lowProjector_channel_iff S (cutoff p S.card) x).mp (h S hS) a (Finset.mem_range.mp ha),smul_zero]

end FQHEResearch.JainJK02WeightedLower
