import FQHEResearch.StaticD03Expand

/-! Positive kernels tested on arbitrary finite labelled families.
Keeping the tests in this form permits repeated occupation labels and
a variable number of exterior orbitals. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart
noncomputable section

variable {U V I L : Type} [Fintype I] [DecidableEq L]

def PSD (K : U → U → ℝ) : Prop := ∀ (ι : Type) [Fintype ι] (u : ι → U) (x : ι → ℝ),
  0 ≤ quad K u x

namespace PSD

variable {K : U → U → ℝ}

theorem pull (h : PSD K) (f : V → U) : PSD (fun x y => K (f x) (f y)) :=
  fun ι _ u x => h ι (f ∘ u) x

theorem scale (h : PSD K) {c : ℝ} (hc : 0 ≤ c) :
    PSD (fun x y => c * K x y) := by
  intro ι _ u x
  rw [quad_scale]
  exact mul_nonneg hc (h ι u x)

theorem diagonal (h : PSD K) (a : U → ℝ) :
    PSD (fun x y => a x * a y * K x y) := by
  intro ι _ u x
  refine le_trans (h ι u fun i => x i * a (u i)) (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sum (T : I → U → U → ℝ) (h : ∀ i, PSD (T i)) :
    PSD (fun u v => ∑ i, T i u v) := by
  intro ι _ u x
  rw [quad_sum T]
  exact Finset.sum_nonneg fun i _ => h i ι u x

theorem combine (h : PSD K) (f : V → I → U) (a : V → I → ℝ) :
    PSD (fun x y => ∑ i, ∑ j, a x i * a y j * K (f x i) (f y j)) := by
  intro ι _ u x
  rw [quad_combine K f a]
  exact h _ _ _

theorem gate (h : PSD K) (label : U → L) (w : L → ℝ) (hp : ∀ l, 0 ≤ w l) :
    PSD (fun u v => K u v * if label u = label v then w (label u) else 0) := by
  intro ι _ u x
  rw [quad_gate K u x label w]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (h _ _ _)

theorem splice (K : L → U → U → ℝ) (h : ∀ i, PSD (K i)) (f : U → L) :
    PSD (fun u v => if f u = f v then K (f u) u v else 0) := by
  intro ι _ u x
  let S := Finset.univ.image (f ∘ u)
  let y := fun l i => if f (u i) = l then x i else 0
  refine le_trans (Finset.sum_nonneg (s := S) (fun l _ => h l ι u (y l))) (le_of_eq ?_)
  unfold quad
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem (f (u i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
  · by_cases he : f (u i) = f (u j)
    · simp [y, he]
    · simp [y, he, Ne.symm he]
  · intro l _ hl
    simp [y, Ne.symm hl]

end PSD
end
end FQHEResearch.StaticD03.Sphere