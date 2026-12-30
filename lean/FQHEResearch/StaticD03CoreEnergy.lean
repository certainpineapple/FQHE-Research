import FQHEResearch.StaticD03CoreEntry

/-! Quadratic form of the retained channels. No directions in either
low-level space have been discarded. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem cluster_quad [DecidableEq ι] [DecidableEq κ] (p : ℕ)
    (u : ι → Word 3) (v : κ → Word 2) (t : ℝ) (x : ι → κ → ℝ) :
    quad (clusterEntry p u v t) id (Function.uncurry x) =
    joint (energy p u t) (energy p v t) (fun i => metric (u i) t) (fun j => metric (v j) t) x := by
  have he (i : ι) (j : κ) :
      (∑ z : ι × κ, x i j * clusterEntry p u v t (i,j) z * x z.1 z.2) =
      metric (v j) t * (∑ r, x i j * Chart.entry p (u i) (u r) t * x r j) +
      metric (u i) t * (∑ s, x i j * Chart.entry p (v j) (v s) t * x i s) := by
    simp only [clusterEntry, Fintype.sum_prod_type, mul_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [if_pos rfl]; ring
      · intro s _ hs
        simp [Ne.symm hs]
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by rw [if_pos rfl]; ring
      · intro r _ hr
        simp [Ne.symm hr]
  rw [quad, Fintype.sum_prod_type]
  simp only [Function.uncurry, id, he, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [joint, energy, Finset.mul_sum]

variable {l d e : ℕ} {f : Plane.P 3} {g : Plane.P 2}
  (A : Sector l d f ι) (B : Sector l e g κ)

def inside (N : ℕ) (a : ι × κ) := join N (A.words a.1) (B.words a.2)

theorem retained_quad :
    ∀ᶠ N : ℕ in atTop, ∀ x : ι → κ → ℝ,
    quad (contribution (l+1) N (d+3) (e+2) true) (inside A B N) (Function.uncurry x) =
      Block.internal A.localBlock B.localBlock (1/N) x := by
  classical
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun b =>
    core_entry A.basis B.basis a b] with N hn x
  refine Eq.trans ?_ (cluster_quad (l+1) A.words B.words (1/N) x)
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    congrArg (fun z => x a.1 a.2 * z * x b.1 b.2) (hn a b)

end
end FQHEResearch.StaticD03.Sphere