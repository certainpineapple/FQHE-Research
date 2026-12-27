import FQHEResearch.JainA06ShellReading
import FQHEResearch.JainA06ShellKernel
import FQHEResearch.JainA01OriginalBoundary
import FQHEResearch.JainA05Eigenspace

/-! The closed-shell-only problem, distinct from matching small
particle kernels at common flux. Shell 0 has four particles. -/

open MvPolynomial
namespace FQHEResearch.JainA06
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02AngularProjector
open JainA02PhysicalH0 JainA02LadderAlgebra JainA08Occupation
open JainA02OriginalEq13 JainA01OriginalHamiltonian JainA01HighestProjection
open JainA02PhysicalAdjoint JainA02FluxHilbert JainA05LocalKernel
open JainA02FourBoundary JainA01OriginalBoundary

def size : ℕ → ℕ
  | 0 => 3
  | s+1 => N s

def cap (p : ℕ) : ℕ → ℕ
  | 0 => p*3
  | s+1 => flux s p

noncomputable def native (p : ℕ) : (s : ℕ) → P (size s)
  | 0 => nativeFour p
  | s+1 => physicalNative s p

/-- Only kernels of the fixed functional matter. At sizes where the
direction is omitted (v = 0), it imposes no condition. -/
def FixedTest (p k m : ℕ) (q : ∀ s, Direction k (cap p s)) :=
  ∃ A : P k →ₗ[ℂ] ℂ, ∀ s, (q s).v ≠ 0 → ∀ f : FluxSpace k (cap p s),
    Before p f.val → physicalEquiv _ _ f ∈ peakSpace Finset.univ m →
    (reading (q s) f.val = 0 ↔ A f.val = 0)

/-- One extra term besides the prescribed pair terms. For p ≥ 3 only
the triple test on the pair-allowed sector is fixed across shells. -/
structure ShellTerm (p : ℕ) where
  k : ℕ
  order : 2 ≤ k
  m : ℕ
  q : ∀ s, Direction k (cap p s)
  degree : ∀ s, (q s).m = m
  present : ∃ B, ∀ s ≥ B, (q s).v ≠ 0
  tripleStats : k = 2 → p ≤ 2 → ∀ s,
    Statistics p ((physicalEquiv _ _).symm (q s).v).val
  tripleFixed : k = 2 → 3 ≤ p → FixedTest p k m q

variable {p s : ℕ} {I : Type} (L : I → ShellTerm p)

def ShellKernel (s : ℕ) (x : H (size s) (cap p s)) :=
  Level p 1 x ∧ ∀ i, Satisfies ((L i).q s) x

def UniqueShells :=
  ∀ s, ∀ f : FluxSpace (size s) (cap p s), Statistics p f.val →
    (ShellKernel L s (physicalEquiv _ _ f) ↔ ∃ a : ℂ, f.val = a • native p s)

theorem target_shell (hp : 1 ≤ p) (s : ℕ) (f : FluxSpace (size s) (cap p s))
    (hf : Statistics p f.val) :
    Target p (physicalEquiv _ _ f) ↔ ∃ a : ℂ, f.val = a • native p s := by
  let g := fun _ : ℕ => (1:ℝ)
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  unfold Target
  rw [← original_levels p g 1 hg one_pos]
  cases s with
  | zero => exact original_Eq31_four p hp g 1 hg f hf
  | succ n => exact original_Eq31 n p hp g 1 hg one_pos f hf

noncomputable def shellList (s : ℕ) : PairIndex p ⊕ I → Term (cap p s) :=
  Sum.elim (fun i => ⟨1,pairDirection _ p i⟩) (fun i => ⟨(L i).k,(L i).q s⟩)

theorem shell_hamiltonian [Fintype I] (s : ℕ)
    (v : PairIndex p ⊕ I → ℝ) (hv : ∀ i, 0 < v i)
    (f : FluxSpace (size s) (cap p s)) (hs : Statistics p f.val) :
    hamiltonian (shellList L s) v (physicalEquiv _ _ f) = 0 ↔
      ShellKernel L s (physicalEquiv _ _ f) := by
  rw [hamiltonian_zero_iff _ _ hv,ShellKernel,← pair_level hs]
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  · rintro ⟨ha,hb⟩ (i|i)
    · exact ha i
    · exact hb i

end FQHEResearch.JainA06
