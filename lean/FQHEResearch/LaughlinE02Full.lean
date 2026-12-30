import FQHEResearch.LaughlinE02Restriction
import FQHEResearch.LaughlinE02Complete

/-! The Schur coordinates in a physical cut are the indicated
rectangular submatrix of those before either orbital truncation. -/

open Matrix MvPolynomial
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a b A B : ℕ} {d : ℤ}

/-- Keep the entire sphere for each of the two labelled groups. -/
abbrev full (N : ℕ) := flux 2 N + 1

theorem full_reflect (e : Layout N a b) (d : ℤ) :
    block (opposite e) 2 (full N) (full N) d = (block e 2 (full N) (full N) d)ᵀ := by
  ext y x
  let q := join e x.val (flip (flux 2 N) y.val)
  have hb (i : Fin N) : q i ≤ flux 2 N := by
    simp only [q, join, Function.comp_apply]
    cases e i with
    | inl k => exact Nat.le_of_lt_succ (x.property.1 k)
    | inr k => exact Nat.sub_le _ _
  have he : join (opposite e) y.val (flip (flux 2 N) x.val) = flip (flux 2 N) q := by
    rw [join_opposite]
    funext i
    simp only [flip, q, join, Function.comp_apply]
    cases e i with
    | inl k => rfl
    | inr k => exact (Nat.sub_sub_self (Nat.le_of_lt_succ (y.property.1 k))).symm
  have h := reflected_coeff 2 q hb
  rw [parity_sq, one_mul] at h
  rw [block, of_apply, he, transpose_apply, block, of_apply]
  exact h

theorem full_reconstruct (e : Layout N a b) (d : ℤ) :
    schurWindow a (full N) d * coordinates e (full N) (full N) d *
      (schurWindow b (full N) d)ᵀ = block e 2 (full N) (full N) d := by
  have h := recover_left (opposite e) (full N) (full N) d
  rw [full_reflect] at h
  rw [coordinates, ← Matrix.mul_assoc, ← Matrix.mul_assoc, recover_left,
    Matrix.mul_assoc, ← transpose_mul]
  simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose h

theorem expansion_entry (M : Matrix (Label a A d) (Label b B d) ℂ)
    (x : Orb 2 a A d) (y : Orb 2 b B d) :
    (schurWindow a A d * M * (schurWindow b B d)ᵀ) x y =
      ∑ p, schurWindow a A d x p * ∑ q, schurWindow b B d y q * M p q := by
  rw [Matrix.mul_assoc, mul_apply]
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_apply]
  simp only [transpose_apply, mul_comm (M p _)]

theorem coordinates_submatrix (e : Layout N a b) (hA : A ≤ full N) (hB : B ≤ full N)
    (d : ℤ) : coordinates e A B d =
      (coordinates e (full N) (full N) d).submatrix (widenLabel hA) (widenLabel hB) := by
  symm
  apply schur_unique
  ext x y
  have h := congrArg (fun M => M (widenOrb hA x) (widenOrb hB y)) (full_reconstruct e d)
  dsimp only at h
  rw [expansion_entry, restrict_sum hA] at h
  simp_rw [restrict_sum hB] at h
  rw [expansion_entry]
  exact h

/-- Equality of the two ranks in (9) for the Schur case. -/
theorem coordinates_rank (e : Layout N a b) (hc : A+B = flux 2 N + 1) (d : ℤ) :
    (coordinates e A B d).rank = (block e 2 A B d).rank := by
  apply le_antisymm
  · rw [coordinates]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · rw [← schur_reconstruct e hc d]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- The signed minor can be selected already before the cut. -/
theorem schurMinor_full (e : Layout N a b) (hA : A ≤ N-1) (hB : N ≤ B)
    (hc : A+B = flux 2 N + 1) (d : ℤ) :
    schurMinor e hA hB d = (-1 : ℂ)^d.toNat •
      (coordinates e (full N) (full N) d).submatrix
        (widenLabel (show A ≤ full N by unfold full; omega))
        (widenLabel (show B ≤ full N by unfold full; omega) ∘ transposeLabel e hA hB) := by
  have ha : A ≤ full N := by unfold full; omega
  have hb : B ≤ full N := by unfold full; omega
  rw [schurMinor, coordinates_submatrix e ha hb]
  rfl

end FQHEResearch.Laughlin.Boson
