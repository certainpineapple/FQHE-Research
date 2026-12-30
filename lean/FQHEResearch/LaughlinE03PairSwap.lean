import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! De Bruijn reduction, first step. Adding a symmetric part to the
two-column kernel does not change the alternating contraction. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Equiv Equiv.Perm Sum Finset

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]

def paired (A : ι → ι ⊕ ι → ι ⊕ ι → R) (σ : Perm (ι ⊕ ι)) :=
  ((sign σ : ℤ) : R) * ∏ i, A i (σ (inl i)) (σ (inr i))

theorem paired_one (A B : ι → ι ⊕ ι → ι ⊕ ι → R) (i : ι)
    (he : ∀ j, j ≠ i → A j = B j)
    (hs : ∀ x y, A i x y - A i y x = B i x y - B i y x) :
    ∑ σ, paired A σ = ∑ σ, paired B σ := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  let τ : Perm (ι ⊕ ι) := swap (inl i) (inr i)
  refine sum_involution (fun σ _ => σ * τ) ?_ ?_ (fun _ _ => mem_univ _) ?_
  · intro σ _
    let D := ∏ j ∈ univ.erase i, A j (σ (inl j)) (σ (inr j))
    have step (C : ι → ι ⊕ ι → ι ⊕ ι → R) (hc : ∀ j, j ≠ i → A j = C j) :
        paired C σ + paired C (σ * τ) =
          ((sign σ : ℤ) : R) * D * (C i (σ (inl i)) (σ (inr i)) -
            C i (σ (inr i)) (σ (inl i))) := by
      have h1 : ∏ j ∈ univ.erase i, C j (σ (inl j)) (σ (inr j)) = D :=
        prod_congr rfl fun j hj => by rw [hc j (mem_erase.mp hj).1]
      have h2 : ∏ j ∈ univ.erase i, C j ((σ*τ) (inl j)) ((σ*τ) (inr j)) = D := by
        rw [← h1]
        apply prod_congr rfl
        intro j hj
        have hn := (mem_erase.mp hj).1
        simp [τ, swap_apply_def, hn]
      rw [paired, paired, ← prod_erase_mul _ _ (mem_univ i), h1,
        ← prod_erase_mul _ (fun j => C j ((σ*τ) (inl j)) ((σ*τ) (inr j))) (mem_univ i), h2]
      simp [τ, sign_swap, mul_sub, mul_assoc, sub_eq_add_neg, mul_add]
    rw [← add_sub_add_comm, step A (by intros; rfl), step B he, hs, sub_self]
  · intro σ _ _ heq
    have hx := congrArg (fun α : Perm (ι ⊕ ι) => α (inl i)) heq
    simp [τ] at hx
  · intro σ _
    simp [τ, mul_assoc]

def contraction (A : ι ⊕ ι → ι ⊕ ι → R) := ∑ σ, paired (fun _ => A) σ

theorem contraction_eq (A B : ι ⊕ ι → ι ⊕ ι → R)
    (hs : ∀ x y, A x y - A y x = B x y - B y x) :
    contraction A = contraction B := by
  have h (t : Finset ι) : (∑ σ, paired (fun j => if j ∈ t then A else B) σ) =
      contraction B := by
    induction t using Finset.induction_on with
    | empty => simp [contraction]
    | @insert i t hi ih =>
      rw [← ih]
      apply paired_one _ _ i
      · intro j hj
        simp [hj]
      · simpa [hi] using hs
  simpa [contraction] using h univ

end FQHEResearch.LaughlinE03