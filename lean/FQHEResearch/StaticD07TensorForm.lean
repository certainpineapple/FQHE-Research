import FQHEResearch.StaticD07Stationarity

/-! Rationality of the constrained product minimizer. Flattening the
two indices exposes an ordinary rational Kronecker sum. -/

namespace FQHEResearch.StaticD07
open StaticD03
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (A : ι → ι → ℝ) (B : κ → κ → ℝ) (g : ι → ℝ) (h : κ → ℝ)

def tensorK (i j : ι × κ) : ℝ :=
  (if i.2 = j.2 then h i.2 * A i.1 j.1 else 0) +
  (if i.1 = j.1 then g i.1 * B i.2 j.2 else 0)

theorem tensor_bil (x : ι × κ → ℝ) :
    bil (tensorK A B g h) x x =
    joint (fun y => bil A y y) (fun y => bil B y y) g h (Function.curry x) := by
  have row (i : ι) (j : κ) :
      (∑ y, x (i,j) * tensorK A B g h (i,j) y * x y) =
      h j * (∑ a, x (i,j) * A i a * x (a,j)) +
      g i * (∑ b, x (i,j) * B j b * x (i,b)) := by
    rw [Fintype.sum_prod_type]
    simp only [tensorK, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp [ite_mul, mul_ite, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [Finset.sum_comm]
    simp [ite_mul, mul_ite, Finset.mul_sum, mul_assoc, mul_left_comm]
  rw [bil, Fintype.sum_prod_type]
  simp only [row, Finset.sum_add_distrib, joint, bil, Function.curry_apply]
  congr 1
  · rw [Finset.sum_comm]
    simp [Finset.mul_sum]
  simp [Finset.mul_sum]

theorem product_fromQ (hA : ∀ i j, FromQ (A i j)) (hB : ∀ i j, FromQ (B i j))
    (hg : ∀ i, FromQ (g i)) (hh : ∀ j, FromQ (h j))
    {L : Set ι} {R : Set κ} {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, FromQ (a i)) (hb : ∀ j, FromQ (b j))
    {q : (ι → κ → ℝ) → ℝ} (he : q = joint (fun y => bil A y y) (fun y => bil B y y) g h)
    (hq : ∀ x, 0 ≤ q x) (hs : Strict q)
    {x : ι → κ → ℝ} (hx : x ∈ both L R a b)
    (hm : ∀ y ∈ both L R a b, q x ≤ q y) : ∀ i j, FromQ (x i j) := by
  let K := tensorK A B g h
  have hit (z) : bil K z z = q (Function.curry z) := by rw [he, ← tensor_bil]
  have hk (i j) : FromQ (K i j) := by
    apply FromQ.add
    · split_ifs
      · exact (hh _).mul (hA _ _)
      exact FromQ.zero
    · split_ifs
      · exact (hg _).mul (hB _ _)
      exact FromQ.zero
  have hn (z) : 0 ≤ bil K z z := by rw [hit]; exact hq _
  have ht : Strict (fun z => bil K z z) := by
    intro z hz
    change 0 < bil K z z
    rw [hit]
    apply hs
    exact fun hc => hz (funext fun ⟨i,j⟩ => congrFun (congrFun hc i) j)
  let low : Set (ι × κ) := {z | z.1 ∈ L ∧ z.2 ∈ R}
  let v (z : ι × κ) := a z.1 * b z.2
  have hv : Function.uncurry x ∈ fixed low v := fun i hi => hx i.1 hi.1 i.2 hi.2
  have ho (y) (hy : y ∈ fixed low v) :
      bil K (Function.uncurry x) (Function.uncurry x) ≤ bil K y y := by
    rw [hit, hit]
    exact hm _ (fun i hi j hj => hy (i,j) ⟨hi,hj⟩)
  exact fun i j => minimizer_fromQ K hk hn ht (fun _ => (ha _).mul (hb _)) hv ho (i,j)

end
end FQHEResearch.StaticD07
