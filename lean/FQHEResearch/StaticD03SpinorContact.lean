import FQHEResearch.StaticD03SpinorGram

/-! The contact used in the full Schur minimization is the uniform
spinor integral with the D.1 prefactor and TK convention. The two
factors of N+1 come from the normalization of the two orbitals. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart StaticD01 MeasureTheory
noncomputable section

variable {N : ℕ} {x y : Chart.Pair}

def orbitalJet (N : ℕ) (q : Bool) (x : Chart.Pair) (k h : ℕ) (t : Axis) :=
  ∑ a : Side, factor N q x a * radialJet N k h (mono N q x a) t

theorem orbital_taylor (hn : 0 < N) (q : Bool) (hx : valid N x.1 ∧ valid N x.2)
    (k h : ℕ) (t : Axis) (ht : t.val < 1) :
    orbitalJet N q x k h t =
      (∑ a : Side, factor N q x a * spinorJet N k h (mono N q x a) (radius N t)) *
        (Real.sqrt (1-t.val))^(2*N+4) := by
  rw [orbitalJet, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : factor N q x a = 0
  · simp [ha]
  unfold factor at ha
  rw [mul_assoc, spinor_radial hn _ (profile_allowed hx.1 hn (left_ne_zero_of_mul ha)).1
    (profile_allowed hx.2 hn (right_ne_zero_of_mul ha)).1 t ht]

theorem jet_integral (hn : 0 < N) (q : Bool) (k h : ℕ) (hx : valid N x.1 ∧ valid N x.2)
    (hy : valid N y.1 ∧ valid N y.2) (hm : momentum x = momentum y) :
    (∑ a : Side, ∑ b : Side, factor N q x a * factor N q y b *
      orderedJet N k h (mono N q x a) (mono N q y b)) =
    N * ∫ t : Axis, orbitalJet N q x k h t * orbitalJet N q y k h t ∂uniform := by
  have hc (u : Product) : Continuous (radialJet N k h u) :=
    continuous_finset_sum _ fun _ _ => continuous_const.mul (ContinuousMap.continuous _)
  have he := mixed_gram (factor N q x) (factor N q y) (fun a => radialJet N k h (mono N q x a))
    (fun b => radialJet N k h (mono N q y b)) (fun _ => hc _) (fun _ => hc _)
  unfold orbitalJet
  rw [he]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : factor N q x a = 0
  · simp [ha]
  by_cases hb : factor N q y b = 0
  · simp [hb]
  rw [ordered_integral hn q k h a b hx hy hm ha hb]
  ring

theorem physical_integral (p : ℕ) (hn : 0 < N) (hx : valid N x.1 ∧ valid N x.2)
    (hy : valid N y.1 ∧ valid N y.2) :
    let q := axis N (momentum x)
    physical p N x y =
    if momentum x = momentum y then sphereWeight p N * ((N:ℝ)+1)^2 *
      ∑ o : Order p, ∫ t : Axis, orbitalJet N q x o.val.1.val o.val.2.val t *
        orbitalJet N q y o.val.1.val o.val.2.val t ∂uniform
    else 0 := by
  dsimp only
  unfold physical
  split_ifs with hm
  · let q := axis N (momentum x)
    have he (a : Side) :
        (∑ b : Side, factor N q x a * factor N q y b * ∑ o : Order p,
          orderedJet N o.val.1.val o.val.2.val (mono N q x a) (mono N q y b)) =
        ∑ o : Order p, ∑ b : Side, factor N q x a * factor N q y b *
          orderedJet N o.val.1.val o.val.2.val (mono N q x a) (mono N q y b) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    unfold q at he
    unfold matrix
    simp_rw [he]
    rw [Finset.sum_comm,weight_flux p N hn]
    simp_rw [jet_integral hn (axis N (momentum x)) _ _ hx hy hm, ← Finset.mul_sum]
    field_simp
    ring
  · rfl

end
end FQHEResearch.StaticD03.Sphere