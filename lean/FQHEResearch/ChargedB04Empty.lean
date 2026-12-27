import FQHEResearch.ChargedB04OddBound
import FQHEResearch.JainA01OriginalHamiltonian

/-! B04. The odd system N = 2n+1 at single-quasiparticle flux
and below. The two- through five-body projectors already suffice. -/

namespace FQHEResearch.ChargedB04Empty
open FQHEResearch.JainA05LocalKernel
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA01OriginalHamiltonian
open FQHEResearch.ChargedB04OddBound

variable {n p M : ℕ}

/-- No highest-weight assumption, including n = 2 where the
six-particle term is absent. The argument also works for n = 1. -/
theorem original_H0_empty (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hM : M ≤ (2*p+1)*n-2) (g : ℕ → ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j)
    (f : FluxSpace (2*n) M) (hpar : Statistics p f.val)
    (hz : H0 p g (physicalEquiv _ _ f) = 0) : f = 0 :=
  Subtype.ext (local_zero hn hp hM ((K_physical p g hg f).mpr ⟨hpar,hz⟩) f.prop)

/-- No statement on the ordering of positive energies is needed. -/
theorem original_parent_empty (hn : 1 ≤ n) (hp : 1 ≤ p)
    (hM : M ≤ (2*p+1)*n-2) (g : ℕ → ℝ) (g6 : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
    (f : FluxSpace (2*n) M) (hpar : Statistics p f.val)
    (hz : originalH p g g6 (physicalEquiv _ _ f) = 0) : f = 0 :=
  original_H0_empty hn hp hM g hg f hpar ((originalH_zero_iff p g g6 hg hg6 _).mp hz).1

end FQHEResearch.ChargedB04Empty
