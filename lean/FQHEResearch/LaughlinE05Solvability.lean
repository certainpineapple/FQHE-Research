import FQHEResearch.LaughlinE05Iteration
import FQHEResearch.LaughlinE05Squares

namespace FQHEResearch.LaughlinE05
noncomputable section

variable {L flux p : ℕ} {W : ∀ n, Submodule ℝ (State n L)}

theorem selector_kernel (hw : Closed flux W) (hs : Sufficient flux p W)
    {h : ∀ n, Block n L} (hh : ∀ j ≤ p, Penalty (h j))
    (he : ∀ j ≤ p, ∀ x, Kills (h j) x ↔ InSpace (W j) x)
    (a : ℕ) (ha : a ≤ L+1) (x : Ket a L) :
    Kills (hamiltonian flux p h a) x ↔ InSpace (W a) x := by
  induction a with
  | zero => rw [kernel_vacuum hh,he 0 (Nat.zero_le _)]
  | succ a ih =>
    rw [kernel_step hh]
    constructor
    · rintro ⟨hz,hk⟩
      by_cases hpa : a+1 ≤ p
      · exact (he _ hpa x).mp (hz hpa)
      · exact hs a ha (by omega) x (fun i => (ih (by omega) _).mp (hk i))
    · intro hx
      exact ⟨fun hpa => (he _ hpa x).mpr hx,
        fun i => (ih (by omega) _).mpr (hw a ha x hx i)⟩

/-- Exact interaction-order criterion for arbitrary contraction-stable
families. The same local matrices are lifted on every particle sector. -/
theorem realizes_iff (hw : Closed flux W) :
    Realizes flux p W ↔ Sufficient flux p W := by
  refine ⟨realizes_necessary hw,fun hs => ?_⟩
  choose h hh using fun n => local_selector (W n)
  have hp : ∀ j ≤ p, Penalty (h j) := fun j _ => (hh j).2.1
  exact ⟨h,fun j _ => (hh j).1,fun a ha => ⟨hamiltonian_positive hp flux a,
    selector_kernel hw hs hp (fun j _ => (hh j).2.2) a ha⟩⟩

end
end FQHEResearch.LaughlinE05
