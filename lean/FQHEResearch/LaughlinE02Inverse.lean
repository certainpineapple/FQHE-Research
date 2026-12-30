import FQHEResearch.LaughlinE02Mixed

/-! The finite Hankel inverse used to change the south-pole tests.
Reversing columns turns these into unit triangular Toeplitz matrices. -/

open Equiv Matrix
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {R : Type} [CommRing R] {N : ℕ}

def inverseSeq (h : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 1 else -∑ k : Fin n, inverseSeq h k.val * h (n-k.val)
termination_by n

theorem inverse_sum (h : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), inverseSeq h k * (if k = n then 1 else h (n-k)) =
      if n = 0 then 1 else 0 := by
  rw [Finset.sum_range_succ, if_pos rfl, mul_one]
  conv_lhs => rhs; rw [inverseSeq]
  split
  · next he => subst n; simp
  · rw [Finset.sum_range]
    simp [fun k : Fin n => (Fin.isLt k).ne]

def changeTest (N : ℕ) (h : ℕ → R) : Sq N R :=
  Matrix.of fun i j =>
    if i.val + j.val = N-1 then 1
    else if i.val + j.val < N-1 then h (N-1-(i.val+j.val)) else 0

def southern (N : ℕ) (h : ℕ → R) : Sq N R :=
  Matrix.of fun i j => if N-1 ≤ i.val+j.val then inverseSeq h (i.val+j.val-(N-1)) else 0

theorem change_det (N : ℕ) (h : ℕ → R) :
    (changeTest N h).det = eps R (Fin.revPerm (n := N)) := by
  let τ : Perm (Fin N) := Fin.revPerm
  let T := (changeTest N h).submatrix id τ
  have hu : T.BlockTriangular id := by
    intro i j hij
    change j < i at hij
    simp only [T, submatrix_apply, id_eq, changeTest, of_apply, τ, Fin.revPerm_apply, Fin.val_rev]
    rw [if_neg (by omega), if_neg (by omega)]
  have hd (i : Fin N) : T i i = 1 := by
    simp only [T, submatrix_apply, id_eq, changeTest, of_apply, τ, Fin.revPerm_apply, Fin.val_rev]
    rw [if_pos (by omega)]
  have ht : T.det = 1 := by rw [det_of_upperTriangular hu]; simp [hd]
  unfold T at ht
  rw [det_permute'] at ht
  change eps R τ * (changeTest N h).det = 1 at ht
  have hs : eps R τ * eps R τ = 1 := by
    rw [eps, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  exact (one_mul _).symm.trans (by rw [← hs, mul_assoc, ht, mul_one])

theorem inverse_hankel (N : ℕ) (h : ℕ → R) :
    southern N h * changeTest N h = 1 := by
  ext i j
  rw [mul_apply, one_apply]
  let S := Finset.univ.filter (fun k : Fin N => N-1 ≤ i.val+k.val ∧ k.val+j.val ≤ N-1)
  have hS : ∑ k, southern N h i k * changeTest N h k j =
      ∑ k ∈ S, southern N h i k * changeTest N h k j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [southern, changeTest, of_apply]
    split_ifs <;> first | omega | simp
  rw [hS]
  by_cases hij : i.val < j.val
  · have he : S = ∅ := by ext k; simp [S]; omega
    rw [he, Finset.sum_empty, if_neg (by omega)]
  trans ∑ t ∈ Finset.range (i.val-j.val+1), inverseSeq h t *
    (if t = i.val-j.val then 1 else h (i.val-j.val-t))
  · refine Finset.sum_bij (fun k _ => i.val+k.val-(N-1)) ?_ ?_ ?_ ?_
    · intro k hk; simp [S] at hk; simp; omega
    · intro k hk l hl he
      dsimp only at he
      simp [S] at hk hl
      apply Fin.ext
      omega
    · intro t ht
      simp at ht
      refine ⟨⟨N-1-i.val+t, by omega⟩, ?_, ?_⟩ <;> simp [S] <;> omega
    · intro k hk
      simp [S] at hk
      simp only [southern, changeTest, of_apply, if_pos hk.1]
      split_ifs <;> first | omega | rfl | (congr 2; omega)
  rw [inverse_sum]
  split_ifs <;> first | omega | rfl

end FQHEResearch.Laughlin.Boson
