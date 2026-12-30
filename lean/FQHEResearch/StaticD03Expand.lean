import FQHEResearch.StaticD03GoodEntry

/-! Flatten the permutation, component and channel sums in the
planar matrix. Retain a separate quadratic form per spectator fiber. -/

namespace FQHEResearch.StaticD03.Chart
noncomputable section

variable {ι U V I L : Type} [Fintype ι] [Fintype I] [DecidableEq L]

def quad (K : U → U → ℝ) (f : ι → U) (x : ι → ℝ) :=
  ∑ i, ∑ j, x i * K (f i) (f j) * x j

theorem quad_scale (c : ℝ) (K : U → U → ℝ) (f : ι → U) (x : ι → ℝ) :
    quad (fun u v => c * K u v) f x = c * quad K f x := by
  simp only [quad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem quad_sum (K : I → U → U → ℝ) (f : ι → U) (x : ι → ℝ) :
    quad (fun u v => ∑ i, K i u v) f x = ∑ i, quad (K i) f x := by
  simp only [quad, Finset.sum_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem quad_combine (K : V → V → ℝ) (u : U → I → V) (a : U → I → ℝ)
    (f : ι → U) (x : ι → ℝ) :
    quad (fun y z => ∑ i, ∑ j, a y i * a z j * K (u y i) (u z j)) f x =
      quad K (fun z : ι × I => u (f z.1) z.2) (fun z => x z.1 * a (f z.1) z.2) := by
  simp only [quad, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

def restrict (label : ι → L) (x : ι → ℝ) (l : L) (i : ι) :=
  if label i = l then x i else 0

theorem quad_gate (K : U → U → ℝ) (f : ι → U) (x : ι → ℝ) (label : U → L)
    (w : L → ℝ) :
    quad (fun u v => K u v * if label u = label v then w (label u) else 0) f x =
      ∑ l ∈ Finset.univ.image (label ∘ f), w l * quad K f (restrict (label ∘ f) x l) := by
  simp only [quad, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem (label (f i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
  · by_cases he : label (f i) = label (f j)
    · simp [restrict, he]
      ring
    · simp [restrict, he, Ne.symm he]
  · intro l _ hl
    simp [restrict, Ne.symm hl]

end
end FQHEResearch.StaticD03.Chart