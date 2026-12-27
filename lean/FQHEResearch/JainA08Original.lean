import FQHEResearch.JainA08Reverse

/-! Paper I, §21. The squeezed singlets, the full clustering kernel
and the physical zero modes on a closed shell. Here M+1 counts particles. -/

namespace FQHEResearch.JainA08Original
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA08Singlets
open FQHEResearch.JainA08Forward
open FQHEResearch.JainA08Reverse
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02FourBoundary
open FQHEResearch.JainA02FourCompletion
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0

variable {M n : ℕ}

/-- Equality in the labelled polynomial ring, with both statistics and
the four-particle boundary included. -/
theorem original_squeezing (p : ℕ) (h : M+1 = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    squeezedSinglets h p = algebraicZeroSpace M n p h ∧
    Module.finrank ℂ (squeezedSinglets h p) = (M+1+2)/4 := by
  have hle := squeezed_le_algebraic h hn hp
  rcases hn.eq_or_lt with he | hlt
  · subst n
    have hm : M = 3 := by omega
    subst M
    have heq : squeezedSinglets h p = Z4 p := le_antisymm hle (four_le_squeezed p hp)
    exact ⟨heq,by rw [heq,(four_eq_line p hp).2]⟩
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
    have hm : M = N k := by have := count_eq k; omega
    subst M
    have heq : squeezedSinglets h p = Z k p := le_antisymm hle (closed_le_squeezed k p hp)
    refine ⟨heq,?_⟩
    have hw := original_W_eq_Z k p hp
    rw [heq,← (ZpairEquiv k p).finrank_eq,← hw.1,hw.2.1]
    unfold N
    omega

/-- Literal H₀ with arbitrary positive two- through five-body couplings. -/
theorem original_squeezing_physical (p : ℕ) (h : M+1 = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p)
    (g : ℕ → ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j)
    (f : FluxSpace M (JainA08Root.flux n p)) :
    f.val ∈ squeezedSinglets h p ↔
      Statistics p f.val ∧ H0 p g (physicalEquiv _ _ f) = 0 := by
  constructor
  · intro hf
    exact ⟨((squeezed_iff h f.val).mp hf).1.1,squeezed_physical h hn hp g hg f hf⟩
  · rintro ⟨hstat,hker⟩
    rw [(original_squeezing p h hn hp).1]
    exact physical_zero_algebraic h g hg f hstat hker

/-- Regnault–Bernevig–Haldane counting at p = 2. -/
theorem original_two_fifths (h : M+1 = 2*n) (hn : 2 ≤ n) :
    Module.finrank ℂ (squeezedSinglets h 2) = (M+1+2)/4 :=
  (original_squeezing 2 h hn (by decide)).2

end FQHEResearch.JainA08Original
