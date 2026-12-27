import FQHEResearch.JainA06Necessity

/-! Paper I, §14. Simultaneous matching at two through six particles.
A lower bound even for redundant or zero directions, attained by an
explicit list with no zero directions. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA01OriginalHamiltonian

variable {p M : ℕ} {I : Type} {L : I → Term M}

theorem matches_lower_bound [Fintype I] (hp : 1 ≤ p) (hm : 5*p+1 ≤ M)
    (h : Matches p L) : (p-1)/2 + 4 ≤ Fintype.card I := by
  classical
  choose a ha using forced_pair hm h
  have hb : ∀ j : Fin 4, ∃ i, (L i).k = j.val+2 := by
    intro j
    by_cases hj : j.val+2 ≤ 4
    · obtain ⟨i,he,_⟩ := forced_column hp hm h (by omega) hj
      exact ⟨i,he⟩
    · rw [show j.val+2 = 5 by omega]
      exact forced_six hp hm h
  choose b hb using hb
  have hi : Function.Injective (Sum.elim a b : Index p → I) := by
    rintro (i|i) (j|j) he
    · change a i = a j at he
      exact congrArg Sum.inl (pair_injective p
        ((ha i).2.symm.trans (by rw [he,(ha j).2])))
    · change a i = b j at he
      have hh := (ha i).1
      rw [he,hb] at hh
      omega
    · change b i = a j at he
      have hh := hb i
      rw [he,(ha j).1] at hh
      omega
    · change b i = b j at he
      have hh := hb i
      rw [he,hb] at hh
      exact congrArg Sum.inr (Fin.ext (by omega))
  rw [← reduced_count]
  exact Fintype.card_le_of_injective _ hi

/-- Couplings may be chosen independently for each particle number.
The same list of local directions must serve at every tested size. -/
def EqualKernels (p : ℕ) (L : I → Term M) [Fintype I] : Prop :=
  ∀ n, 1 ≤ n → n ≤ 5 → ∃ (v : I → ℝ) (g : ℕ → ℝ) (g6 : ℝ),
    (∀ i, 0 < v i) ∧ (∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) ∧ 0 < g6 ∧
    ∀ f : FluxSpace n M, Statistics p f.val →
      (hamiltonian L v (physicalEquiv n M f) = 0 ↔
       originalH p g g6 (physicalEquiv n M f) = 0)

theorem equalKernels_matches [Fintype I] (h : EqualKernels p L) : Matches p L := by
  intro n hl hu f hs
  obtain ⟨v,g,g6,hv,hg,h6,he⟩ := h n hl hu
  rw [← hamiltonian_zero_iff _ v hv,he f hs,original_levels p g g6 hg h6]
  rfl

theorem equal_kernel_lower_bound [Fintype I] (hp : 1 ≤ p) (hm : 5*p+1 ≤ M)
    (h : EqualKernels p L) : (p-1)/2 + 4 ≤ Fintype.card I :=
  matches_lower_bound hp hm (equalKernels_matches h)

theorem reduced_matches (hp : 1 ≤ p) (M : ℕ) : EqualKernels p (reduced hp M) := by
  intro n _ _
  refine ⟨fun _ => 1,fun _ => 1,1,fun _ => one_pos,fun _ _ _ => one_pos,one_pos,?_⟩
  exact reduced_equal_kernel hp _ _ _ (fun _ _ _ => one_pos) one_pos (fun _ => one_pos)

def counts (p M : ℕ) : Set ℕ :=
  {r | ∃ (I : Type) (inst : Fintype I) (L : I → Term M),
    letI := inst
    Fintype.card I = r ∧ (∀ i, (L i).dir.v ≠ 0) ∧ EqualKernels p L}

theorem minimum_equal_kernel (hp : 1 ≤ p) (hm : 5*p+1 ≤ M) :
    IsLeast (counts p M) ((p-1)/2 + 4) := by
  refine ⟨⟨Index p,inferInstance,reduced hp M,reduced_count p,reduced_nonzero hp hm,
    reduced_matches hp M⟩,?_⟩
  rintro _ ⟨I,hI,L,rfl,_,he⟩
  exact equal_kernel_lower_bound hp hm he

end FQHEResearch.JainA06
