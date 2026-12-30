import FQHEResearch.LaughlinE02Positive
import FQHEResearch.LaughlinE01Singular

/-! E02. Every cut admits a positive definite Schur minor, with the
smaller orbital window on the row side. -/

open Matrix
open scoped ComplexOrder
noncomputable section
namespace FQHEResearch.Laughlin.Boson

variable {N a b A B : ℕ} {d : ℤ}

theorem schur_posDef (e : Layout N a b) (hA : A ≤ N-1) (hB : N ≤ B)
    (hc : A+B = flux 2 N + 1) (d : ℤ) : (schurMinor e hA hB d).PosDef := by
  refine ⟨?_, fun c h => schur_positive e hA hB hc c h⟩
  rw [schur_gram e hA hB hc]
  exact isHermitian_mul_conjTranspose_self _

/-- The alternative orientation swaps the two particle groups and
reverses the orbitals, preserving the offset d. -/
theorem transposed_gram (e : Layout N a b) (hc : A+B = flux 2 N + 1) (d : ℤ) :
    (∃ (hA : A ≤ N-1) (hB : N ≤ B), (schurMinor e hA hB d).PosDef ∧
      schurMinor e hA hB d = gramFactor e A d * (gramFactor e A d)ᴴ) ∨
    (∃ (hB : B ≤ N-1) (hA : N ≤ A), (schurMinor (opposite e) hB hA d).PosDef ∧
      schurMinor (opposite e) hB hA d =
        gramFactor (opposite e) B d * (gramFactor (opposite e) B d)ᴴ) := by
  by_cases hA : A ≤ N-1
  · have hB : N ≤ B := by unfold flux at hc; omega
    exact Or.inl ⟨hA, hB, schur_posDef e hA hB hc d, schur_gram e hA hB hc d⟩
  have hB : B ≤ N-1 := by unfold flux at hc; omega
  have hN : N ≤ A := by omega
  have h := (Nat.add_comm B A).trans hc
  exact Or.inr ⟨hB, hN, schur_posDef (opposite e) hB hN h d,
    schur_gram (opposite e) hB hN h d⟩

theorem singular_count_eq (e : Layout N a b) (hc : A+B = flux 2 N+1)
    {u : Occupation 2 a A d → ℂ} {v : Occupation 2 b B d → ℂ}
    (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0) :
    singularCount (amplitudes e u v) = min (count a (width 2 a A) d) (count b (width 2 b B) d) := by
  rw [singularCount_eq_rank, amplitudes_rank_eq e hc hu hv]

end FQHEResearch.Laughlin.Boson
