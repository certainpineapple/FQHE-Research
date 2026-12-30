import FQHEResearch.StaticD03Cauchy
import FQHEResearch.StaticD03LocalMoment

/-! Any matrix element between two mixed pairs vanishes, independently
of the choice of simultaneous tangent chart. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter Topology
noncomputable section

def pairAcross (N : ℕ) (b : Bool) (x : Chart.Pair) : Chart.Pair :=
  (place N b x.1, place N (!b) x.2)

theorem mixed_formula (b q : Bool) (x : Chart.Pair) :
    ∀ᶠ N : ℕ in atTop, ∀ a : Side,
      mono N q (pairAcross N b x) a = moving (b == q) (monomial x a) N ∧
      factor N q (pairAcross N b x) a =
        scale x a (1/N) * changeScale N (opposite (b == q) (monomial x a)) := by
  filter_upwards [place_eventual b x.1, place_eventual (!b) x.2] with N h₁ h₂ a
  simp only [mono, factor, pairAcross, coefficient, profileOf, h₁.2.1, h₂.2.1, h₁.2.2, h₂.2.2]
  cases b <;> cases q <;> simp [scale, moving, monomial, opposite, mul_comm, mul_assoc,
    mul_left_comm]

theorem component_decay (p : ℕ) (b c q : Bool) (x y : Chart.Pair) (a d : Side) :
    Tendsto (fun N : ℕ =>
      factor N q (pairAcross N b x) a * factor N q (pairAcross N c y) d *
        ∑ o : StaticD01.Order p, orderedJet N o.val.1.val o.val.2.val
          (mono N q (pairAcross N b x) a) (mono N q (pairAcross N c y) d)) atTop (𝓝 0) := by
  have ht := tendsto_finset_sum Finset.univ fun o : StaticD01.Order p =>
    fun _ => ordered_decay (b == q) (c == q) (monomial x a) (monomial y d)
      o.val.1.val o.val.2.val
  simp only [Finset.sum_const_zero] at ht
  have hs (u : Chart.Pair) (i : Side) := (scale_cont u i).continuousAt.tendsto.comp
    tendsto_one_div_atTop_nhds_zero_nat
  have h := ((hs x a).mul (hs y d)).mul ht
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [mixed_formula b q x,mixed_formula c q y] with N hx hy
  simp only [Function.comp_apply, (hx a).1, (hy d).1, (hx a).2, (hy d).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem matrix_decay (p : ℕ) (b c q : Bool) (x y : Chart.Pair) :
    Tendsto (fun N => matrix p N q (pairAcross N b x) (pairAcross N c y)) atTop (𝓝 0) := by
  have ht := tendsto_finset_sum Finset.univ fun a : Side =>
    fun _ => tendsto_finset_sum Finset.univ fun d : Side =>
      fun _ => component_decay p b c q x y a d
  have hw := (weight_regular p).tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
  simpa only [Finset.sum_const_zero, mul_zero, Function.comp_def, matrix] using hw.mul ht

theorem mixed_decay (p A B : ℕ) (b c : Bool) (x y : Chart.Pair) :
    Tendsto (fun N =>
      partK p N A B false (pairAcross N b x) (pairAcross N c y)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_all.mpr fun q =>
    Metric.tendsto_nhds.mp (matrix_decay p b c q x y) ε hε] with N h
  unfold partK selected cut physical maskPair
  split_ifs <;> simp only [zero_mul, mul_zero, one_mul, dist_self] <;>
    first | exact hε | exact h _

end
end FQHEResearch.StaticD03.Sphere