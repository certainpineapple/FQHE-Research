import FQHEResearch.JainA08GraphRootFusion

/-! A coefficient of the graph after an arbitrary identification of
variables has lower and upper bounds on each cluster. Every internal
edge uses one unit of the lower bound and one unit of the degree cap. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph

variable {I : Type*} [DecidableEq I] {S : Finset I}
variable {a b c d : ℕ} {f g : MvPolynomial I ℂ} {h r : ℕ}

def IntervalBound (S : Finset I) (a b : ℕ) (f : MvPolynomial I ℂ) : Prop :=
  ∀ e, coeff e f ≠ 0 → a ≤ ∑ i ∈ S, e i ∧ (∑ i ∈ S, e i) + a ≤ b

theorem IntervalBound.mul (hf : IntervalBound S a b f) (hg : IntervalBound S c d g) :
    IntervalBound S (a+c) (b+d) (f*g) := by
  intro t ht
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (support_mul f g (mem_support_iff.mpr ht))
  obtain ⟨h₁,h₂⟩ := hf u (mem_support_iff.mp hu)
  obtain ⟨h₃,h₄⟩ := hg v (mem_support_iff.mp hv)
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  omega

theorem IntervalBound.one (S : Finset I) : IntervalBound S 0 0 1 := by
  intro e he
  have hz : e = 0 := by by_contra h; simp [coeff_one, h, Ne.symm h] at he
  simp [hz]

theorem IntervalBound.pow (hf : IntervalBound S a b f) (m : ℕ) :
    IntervalBound S (a*m) (b*m) (f^m) := by
  induction m with
  | zero => simpa using one S
  | succ m ih => rw [pow_succ, Nat.mul_succ, Nat.mul_succ]; exact ih.mul hf

theorem IntervalBound.prod {J : Type*} (s : Finset J) (a b : J → ℕ)
    (f : J → MvPolynomial I ℂ) (hf : ∀ i, IntervalBound S (a i) (b i) (f i)) :
    IntervalBound S (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one S
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.prod_insert hi]
    exact (hf i).mul ih

private theorem edge_interval (S : Finset I) (i j : I) (m : ℕ) :
    IntervalBound S (if i ∈ S ∧ j ∈ S then m else 0)
      ((if i ∈ S then m else 0) + (if j ∈ S then m else 0)) ((X i - X j)^m) := by
  have H : IntervalBound S (if i ∈ S ∧ j ∈ S then 1 else 0)
      ((if i ∈ S then 1 else 0) + (if j ∈ S then 1 else 0)) (X i-X j) := by
    intro e he
    rw [coeff_sub,coeff_X',coeff_X'] at he
    have he' : Finsupp.single i 1 = e ∨ Finsupp.single j 1 = e := by
      by_contra! h; simp [h] at he
    rcases he' with rfl | rfl <;> by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [Finsupp.single_apply,hi,hj]
  simpa [Nat.add_mul,ite_mul] using H.pow m

theorem raw_interval (q : Vertex h r → I) (S : Finset I) (T : Finset (Vertex h r))
    (ht : ∀ v, q v ∈ S ↔ v ∈ T) :
    IntervalBound S (internal T) (T.card * (3*(2*h+r))) (raw fun v => X (q v)) := by
  classical
  let a (u v : Vertex h r) := if u ∈ T ∧ v ∈ T then wt u v else 0
  let b (u v : Vertex h r) := (if u ∈ T then wt u v else 0) + (if v ∈ T then wt u v else 0)
  have ha : internal T = ∑ u, ∑ v, a u v := by
    have row (u : Vertex h r) : ∑ v, a u v = if u ∈ T then ∑ v ∈ T, wt u v else 0 := by
      by_cases hu : u ∈ T <;> simp [a,hu,← Finset.sum_filter]
    simp [row,internal,← Finset.sum_filter]
  have hb : T.card * (3*(2*h+r)) = ∑ u, ∑ v, b u v := by
    simp only [b, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun u v => if v ∈ T then wt u v else 0)]
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ite_add_ite, add_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero,degree, ← Finset.sum_filter]
    simp
  rw [ha,hb,raw]
  refine IntervalBound.prod _ _ _ _ fun u => IntervalBound.prod _ _ _ _ fun v => ?_
  simpa only [a,b,ht] using edge_interval S (q u) (q v) (wt u v)

end FQHEResearch.JainA08Graph
