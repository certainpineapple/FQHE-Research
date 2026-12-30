import FQHEResearch.StaticD03RadialJet

/-! Gram identity for the displaced monomials. In one magnetic
sector each Taylor coefficient carries just one angular frequency. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart StaticD01 MeasureTheory
noncomputable section

theorem mixed_gram {I : Type} [Fintype I] (a b : I → ℝ) (f g : I → Axis → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    ∫ x : Axis, (∑ i, a i * f i x) * (∑ j, b j * g j x) ∂uniform =
    ∑ i, ∑ j, a i * b j * ∫ x : Axis, f i x * g j x ∂uniform := by
  have he (x : Axis) : (∑ i, a i * f i x) * (∑ j, b j * g j x) =
      ∑ i, ∑ j, a i * b j * (f i x * g j x) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  have hc (i j : I) : Continuous (fun x => a i * b j * (f i x * g j x)) :=
    continuous_const.mul ((hf i).mul (hg j))
  simp_rw [he]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum]
    · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    · exact fun j _ => (hc i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact fun i _ => (continuous_finset_sum _ (fun j _ => hc i j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

variable {N : ℕ} {x y : Chart.Pair}

theorem oriented_sum (q : Bool) (hx : valid N x.1 ∧ valid N x.2)
    (hy : valid N y.1 ∧ valid N y.2) (hm : momentum x = momentum y) :
    oriented N q x.1 + oriented N q x.2 = oriented N q y.1 + oriented N q y.2 := by
  have := deficit_bound hx.1
  have := deficit_bound hx.2
  have := deficit_bound hy.1
  have := deficit_bound hy.2
  unfold momentum at hm
  cases q <;> simp only [oriented, Bool.false_eq_true, if_true, if_false] <;> omega

theorem ordered_integral (hn : 0 < N) (q : Bool) (k h : ℕ) (a b : Side)
    (hx : valid N x.1 ∧ valid N x.2) (hy : valid N y.1 ∧ valid N y.2)
    (hm : momentum x = momentum y) (ha : factor N q x a ≠ 0) (hb : factor N q y b ≠ 0) :
    orderedJet N k h (mono N q x a) (mono N q y b) =
      N * ∫ t : Axis, radialJet N k h (mono N q x a) t *
        radialJet N k h (mono N q y b) t ∂uniform := by
  let u := mono N q x a
  let v := mono N q y b
  have he := mixed_gram (pieceJet N k h u) (pieceJet N k h v)
    (fun i => ⇑(radialWave N (profileJet k h u i)))
    (fun j => ⇑(radialWave N (profileJet k h v j)))
    (fun _ => ContinuousMap.continuous _) (fun _ => ContinuousMap.continuous _)
  unfold orderedJet radialJet
  rw [he]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : pieceJet N k h u i = 0
  · unfold u at hi; simp [u,hi]
  by_cases hj : pieceJet N k h v j = 0
  · unfold v at hj; simp [v,hj]
  have hc : charge (profileJet k h u i) = charge (profileJet k h v j) := by
    rw [radial_charge hn q x a hx ha i hi,radial_charge hn q y b hy hb j hj]
    have := oriented_sum q hx hy hm
    omega
  unfold u v at *
  rw [measure,if_pos hc,mul_one,gram]
  ring

end
end FQHEResearch.StaticD03.Sphere