import FQHEResearch.LaughlinE05SlaterFormula

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04
noncomputable section

variable {N ℓ m r a p : ℕ}

/-- The number of independent new conditions after quotienting by
all lower-body consequences. -/
theorem new_conditions_count (hr : 2 ≤ r) (hl : r*(r-1) ≤ ℓ) :
    Module.finrank ℝ (actualNew r (ℓ-1)) = ℓ-r*(r-1)+1 := by
  have he : 1 ≤ ℓ := by
    have : 0 < r*(r-1) := Nat.mul_pos (by omega) (by omega)
    omega
  simpa only [Nat.sub_add_cancel he] using
    (top_rank (B := ℓ-1) hr (by omega : r*(r-1) ≤ ℓ-1+1))

/-- The fifth-filling Hamiltonian uses only the displayed pair and triple
squares, lifted with the same coefficients to every particle sector. -/
theorem fifth_physical (hl : 6 ≤ ℓ) (hh : ℓ ≤ N-1) (ha : a ≤ ℓ) :
    Positive (hamiltonian (5*(N-1)) 3 (fifthTerms (ℓ-1)) a) ∧
      ∀ x, Kills (hamiltonian (5*(N-1)) 3 (fifthTerms (ℓ-1)) a) x ↔
        InSpace (schmidtSpaces N 5 ℓ a) x := by
  have hf : ℓ-1 ≤ 5*(N-1) :=
    le_trans (by omega : ℓ-1 ≤ N-1) (Nat.le_mul_of_pos_left _ (by decide))
  have h := fifth_realizes hf (by omega : 5 ≤ ℓ-1) a (by omega)
  rw [← schmidt_eq_target (N := N) (r := 3) (by decide) (by decide)
    (by omega) hh (by omega : a ≤ N)] at h
  exact h

theorem fifth_density (hl : 6 ≤ ℓ) (hh : ℓ ≤ N-1) (ha : a ≤ ℓ)
    (x : Ket a (ℓ-1)) :
    Kills (hamiltonian (5*(N-1)) 3 (fifthTerms (ℓ-1)) a) x ↔
      ∀ S, sectorVector a (ℓ-1) S (5*(N-1)) x ∈
        Submodule.span ℂ (Set.range (polarDensity N 5 ℓ a S).col) := by
  rw [(fifth_physical hl hh ha).2 x,density_support]

theorem fifth_minimal (hl : 6 ≤ ℓ) (hh : ℓ ≤ N-1) :
    Realizes (5*(N-1)) p (schmidtSpaces N 5 ℓ) ↔ 3 ≤ p :=
  minimum_large (by decide) (by decide) (by omega) hh (by omega)

end
end FQHEResearch.LaughlinE05
