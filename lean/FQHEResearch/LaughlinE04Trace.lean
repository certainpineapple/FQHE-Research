import FQHEResearch.LaughlinE04Schmidt
import FQHEResearch.LaughlinE04Complex

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial Matrix

abbrev AllOccupations (n L : ℕ) := {e : Expo n // StrictMono e ∧ Fits L e}

instance {n L : ℕ} : Fintype (AllOccupations n L) :=
  Fintype.ofInjective
    (fun (e : AllOccupations n L) (i : Fin n) =>
      (⟨e.val i, Nat.lt_succ_of_le (e.property.2 i)⟩ : Fin (L+1)))
    (by
      intro e f h
      apply Subtype.ext
      ext i
      exact congrArg Fin.val (congrFun h i))

/-- The rows are in a single angular block and the columns run over the
entire b-particle occupation basis. The single global state norm is omitted. -/
def orbital (a b m L M S : ℕ) : Matrix (Occupation a L S) (AllOccupations b M) ℝ :=
  Matrix.of fun I J => normFactor (m*(a+b-1)) I.val * normFactor (m*(a+b-1)) J.val *
    coeff I.val (coeff J.val (polarWave a b m))

def reduced (a b m L M S : ℕ) := density (orbital a b m L M S)

variable {a b m L M S U d flux : ℕ}

theorem schmidt_forbidden (h : ∀ k, S ≠ m*a.choose 2+k ∨ U ≠ m*b.choose 2+k)
    (I : Occupation a L S) (J : Occupation b M U) :
    schmidt a b m L M S U flux I J = 0 := by
  rw [sample_mixed, mixed_expansion, map_sum]
  refine sum_eq_zero fun k _ => ?_
  rw [map_moment]
  apply moment_zero
  intro w hw
  rw [sample_simple]
  rcases h (wt w) with hl | hr
  · rw [amplitude_zero (e := I.val) (by rw [I.property.2.2]; exact hl), zero_mul]
  · rw [amplitude_zero (e := J.val) (by rw [J.property.2.2]; exact hr), mul_zero]

theorem below_root (h : S < m*a.choose 2) : orbital a b m L M S = 0 := by
  ext I J
  let K : Occupation b M (∑ i, J.val i) := ⟨J.val,J.property.1,J.property.2,rfl⟩
  exact schmidt_forbidden (m := m) (flux := m*(a+b-1))
    (fun k => Or.inl (by omega)) I K

theorem reduced_rank (a b m L M d : ℕ) :
    (reduced a b m L M (m*a.choose 2+d)).rank =
      (spectral a b m L M d (m*(a+b-1))).rank := by
  rw [reduced, density_rank, ← schmidt_expansion, rank_eq_finrank_span_cols,
    rank_eq_finrank_span_cols]
  apply congrArg (fun S : Submodule ℝ (Sector a m L d → ℝ) => Module.finrank ℝ S)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨J,rfl⟩
    by_cases h : ∑ i, J.val i = m*b.choose 2+d
    · let K : Sector b m M d := ⟨J.val,J.property.1,J.property.2,h⟩
      exact Submodule.subset_span ⟨K,rfl⟩
    · have hz : (orbital a b m L M (m*a.choose 2+d)).col J = 0 := by
        funext I
        let K : Occupation b M (∑ i, J.val i) := ⟨J.val,J.property.1,J.property.2,rfl⟩
        exact schmidt_forbidden (m := m) (flux := m*(a+b-1)) (fun k => by omega) I K
      rw [hz]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨J,rfl⟩
    exact Submodule.subset_span ⟨⟨J.val,J.property.1,J.property.2.1⟩,rfl⟩

end FQHEResearch.LaughlinE04
