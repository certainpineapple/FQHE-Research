import FQHEResearch.StaticD03Alternant

/-! Labelled pair form, with every other orbital tested for equality.
Summing both orientations with weight 1/2 avoids any choice of order
on the set of slots. -/

namespace FQHEResearch.StaticD03.Sphere
open Equiv
noncomputable section

variable {S U : Type} [Fintype S] [DecidableEq S] [DecidableEq U]

abbrev Two (U : Type) := U × U

def idle (g : U → ℝ) (x y : U) := if x = y then g x else 0

def other (g : U → ℝ) (x y : S → U) (i j k : S) :=
  if k = i ∨ k = j then 1 else idle g (x k) (y k)

def piece (g : U → ℝ) (K : Two U → Two U → ℝ) (x y : S → U) (i j : S) :=
  if i = j then 0 else K (x i,x j) (y i,y j) * ∏ k, other g x y i j k

def labelled (g : U → ℝ) (K : Two U → Two U → ℝ) (x y : S → U) :=
  (∑ i, ∑ j, piece g K x y i j) / 2

theorem piece_nonneg (g : U → ℝ) (hg : ∀ u, 0 ≤ g u) (K : Two U → Two U → ℝ)
    (hp : PSD K) (i j : S) : PSD (fun x y => piece g K x y i j) := by
  by_cases h : i = j
  · intro ι _ u x
    simp [Chart.quad, piece, h]
  have he (T : Finset S) : PSD (fun (x y : S → U) =>
      K (x i,x j) (y i,y j) * ∏ k ∈ T, other g x y i j k) := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, mul_one]
      exact hp.pull fun x : S → U => (x i,x j)
    | @insert k T hk ih =>
      simp only [Finset.prod_insert hk]
      by_cases ht : k = i ∨ k = j
      · have ho (x y : S → U) : other g x y i j k = 1 := if_pos ht
        simpa only [ho, one_mul] using ih
      · have ho (x y : S → U) : other g x y i j k =
            if x k = y k then g (x k) else 0 := if_neg ht
        simp only [ho]
        convert ih.gate (fun x => x k) g hg using 1
        funext x y
        ring
  simpa only [piece, if_neg h] using he Finset.univ

theorem labelled_pos (g : U → ℝ) (hg : ∀ u, 0 ≤ g u)
    (K : Two U → Two U → ℝ) (hp : PSD K) :
    PSD (fun x y : S → U => labelled g K x y) := by
  have h := PSD.sum (fun i : S => fun x y => ∑ j : S, piece g K x y i j)
    (fun i => PSD.sum (fun j : S => fun x y => piece g K x y i j) (piece_nonneg g hg K hp i))
  simpa only [labelled, inv_mul_eq_div] using h.scale (show 0 ≤ (2:ℝ)⁻¹ by norm_num)

theorem piece_perm (g : U → ℝ) (K : Two U → Two U → ℝ) (x y : S → U)
    (σ : Perm S) (i j : S) :
    piece g K (x ∘ σ) (y ∘ σ) i j = piece g K x y (σ i) (σ j) := by
  simp only [piece, Function.comp_apply, σ.injective.eq_iff]
  congr 2
  exact Fintype.prod_equiv σ _ _ fun k => by simp [other]

theorem labelled_invariant (g : U → ℝ) (K : Two U → Two U → ℝ) :
    invariant (fun x y : S → U => labelled g K x y) := by
  intro x y σ
  unfold labelled
  have he : ∀ i, ∑ j, piece g K (x ∘ σ) (y ∘ σ) i j = ∑ j, piece g K x y (σ i) j :=
    fun i => Fintype.sum_equiv σ _ _ (piece_perm g K x y σ i)
  simp only [he]
  rw [Equiv.sum_comp σ (fun i => ∑ j, piece g K x y i j)]

theorem labelled_add (g : U → ℝ) (K L : Two U → Two U → ℝ) (x y : S → U) :
    labelled g (fun a b => K a b + L a b) x y = labelled g K x y + labelled g L x y := by
  unfold labelled
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by unfold piece; split_ifs <;> simp [add_mul]

end
end FQHEResearch.StaticD03.Sphere