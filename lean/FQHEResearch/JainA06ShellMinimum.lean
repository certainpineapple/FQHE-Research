import FQHEResearch.JainA06ShellCount
import FQHEResearch.JainA06ShellUpper

/-! Paper I, §14. Minimum number of extra terms for the prescribed
closed-shell zero-mode lines, with the pair exclusions held fixed. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel

variable {p : ℕ} {I : Type} [Fintype I] {L : I → ShellTerm p}

/-- For each shell there is a choice of positive couplings giving
the prescribed zero modes. An omitted direction has zero projector. -/
def PositiveShells (L : I → ShellTerm p) : Prop :=
  ∀ s, ∃ v : PairIndex p ⊕ I → ℝ, (∀ i, 0 < v i) ∧
    ∀ f : FluxSpace (size s) (cap p s), Statistics p f.val →
      (hamiltonian (shellList L s) v (physicalEquiv _ _ f) = 0 ↔
        ∃ a : ℂ, f.val = a • native p s)

theorem positive_shells_iff : PositiveShells L ↔ UniqueShells L := by
  constructor
  · intro h s f hf
    obtain ⟨v,hv,hz⟩ := h s
    rw [← shell_hamiltonian L s v hv f hf]
    exact hz f hf
  · intro h s
    refine ⟨fun _ => 1,fun _ => one_pos,?_⟩
    intro f hf
    rw [shell_hamiltonian L s _ (fun _ => one_pos) f hf]
    exact h s f hf

theorem positive_shell_lower_bound (hp : 1 ≤ p) (h : PositiveShells L) :
    4 ≤ Fintype.card I :=
  closed_shell_lower_bound hp (positive_shells_iff.mp h)

theorem four_terms_kernel (hp : 1 ≤ p) (s : ℕ)
    (v : PairIndex p ⊕ Fin 4 → ℝ) (hv : ∀ i, 0 < v i)
    (f : FluxSpace (size s) (cap p s)) (hs : Statistics p f.val) :
    hamiltonian (shellList (fourTerms hp) s) v (physicalEquiv _ _ f) = 0 ↔
      ∃ a : ℂ, f.val = a • native p s :=
  (shell_hamiltonian _ _ v hv f hs).trans (four_terms_unique hp s f hs)

def closedCounts (p : ℕ) : Set ℕ :=
  {r | ∃ (I : Type) (inst : Fintype I) (L : I → ShellTerm p),
    letI := inst
    Fintype.card I = r ∧ PositiveShells L}

theorem minimum_closed_shells (hp : 1 ≤ p) : IsLeast (closedCounts p) 4 := by
  refine ⟨⟨Fin 4,inferInstance,fourTerms hp,Fintype.card_fin 4,
    positive_shells_iff.mpr (four_terms_unique hp)⟩,?_⟩
  rintro _ ⟨I,hI,L,rfl,h⟩
  exact positive_shell_lower_bound hp h


end FQHEResearch.JainA06
