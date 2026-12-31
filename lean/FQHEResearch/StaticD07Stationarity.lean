import FQHEResearch.StaticD07Descent

/-! Every minimizer of a strictly positive rational form with fixed
rational coordinates is rational. Only the free rows are differentiated. -/

namespace FQHEResearch.StaticD07
open StaticD03
noncomputable section

variable {ι : Type} [Fintype ι] (K : ι → ι → ℝ)

def gradient (x : ι → ℝ) (i : ι) := ∑ j, (K i j + K j i) * x j

theorem gradient_sum (x : ι → ℝ) : ∑ i, x i * gradient K x i = 2 * bil K x x := by
  simp only [gradient, add_mul, Finset.sum_add_distrib, mul_add, two_mul,
    Finset.mul_sum, bil]
  congr 1
  · simp [mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem stationary_row (q : ∀ x, 0 ≤ bil K x x)
    {L : Set ι} {a x : ι → ℝ} (hx : x ∈ fixed L a)
    (hm : ∀ y ∈ fixed L a, bil K x x ≤ bil K y y) {i : ι} (hi : i ∉ L) :
    gradient K x i = 0 := by
  classical
  let v (j : ι) := if i = j then (1:ℝ) else 0
  let t := gradient K x i / (bil K v v + 1)
  have ht : t * (bil K v v + 1) = gradient K x i :=
    div_mul_cancel₀ _ (by linarith [q v] : bil K v v + 1 ≠ 0)
  have hs : x - t • v ∈ fixed L a := by
    intro j hj
    have hn : i ≠ j := fun h => hi (h ▸ hj)
    simp [v, hn, hx j hj]
  have hg : gradient K x i = bil K v x + bil K x v := by
    simp [gradient, bil, v, ite_mul, mul_ite, add_mul, Finset.sum_add_distrib,
      mul_comm (x _)]
  have h := hm _ hs
  rw [bil_sub] at h
  rw [hg] at ht
  have hz : t = 0 := by nlinarith [congrArg (fun r : ℝ => t*r) ht]
  rw [hg, ← ht, hz, zero_mul]

theorem minimizer_fromQ (hK : ∀ i j, FromQ (K i j))
    (hq : ∀ x, 0 ≤ bil K x x) (hs : Strict (fun x => bil K x x))
    {L : Set ι} {a x : ι → ℝ} (ha : ∀ i, FromQ (a i)) (hx : x ∈ fixed L a)
    (hm : ∀ y ∈ fixed L a, bil K x x ≤ bil K y y) :
    ∀ i, FromQ (x i) := by
  obtain ⟨r,hr,hfix⟩ := FromQ.project
  let w (i) := x i - r (x i)
  have he (i : ι) : w i * gradient K w i = 0 := by
    by_cases hi : i ∈ L
    · simp [w, hx i hi, hfix _ (ha i)]
    have h := stationary_row K hq hx hm hi
    have hr' : gradient K w i = gradient K x i - r (gradient K x i) := by
      simp only [gradient, w, mul_sub, Finset.sum_sub_distrib, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => ((hK i j).add (hK j i)).scalar r (x j) |>.symm
    rw [hr', h, map_zero, sub_zero, mul_zero]
  have hz : w = 0 := by
    by_contra hn
    have hb := gradient_sum K w
    simp only [he, Finset.sum_const_zero] at hb
    linarith [show 0 < bil K w w from hs _ hn]
  intro i
  have hi : x i - r (x i) = 0 := congrFun hz i
  rw [sub_eq_zero.mp hi]
  exact hr _

end
end FQHEResearch.StaticD07
