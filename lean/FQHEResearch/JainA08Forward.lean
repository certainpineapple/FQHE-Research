import FQHEResearch.JainA08Singlets
import FQHEResearch.JainA02SingletRelative

/-! Paper I, §21. From actual squeezed highest weights to physical H₀. -/

open MvPolynomial
namespace FQHEResearch.JainA08Forward
open FQHEResearch.JainA08Root
open FQHEResearch.JainA08Singlets
open FQHEResearch.JainA08Support
open FQHEResearch.JainA02SingletRelative
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalH0

variable {N n p : ℕ}

theorem squeezed_relative (h : N+1 = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p)
    {f : P N} (hf : f ∈ squeezedSinglets h p)
    (S : Finset (Fin (N+1))) (hS : S ∈ activeClusters N)
    (o : Fin (N+1)) (ho : o ∈ S) : f ∈ relativeIdeal o S (cutoff p S.card) := by
  have hs : 2 ≤ S.card ∧ S.card ≤ 5 := (Finset.mem_filter.mp hS).2
  exact origin_order_to_relative S o ho f ((squeezed_iff h f).mp hf).2
    (squeezed_origin h hn hp hf S hs.1 hs.2)

theorem squeezed_physical (h : N+1 = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p)
    (g : ℕ → ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j)
    (f : FluxSpace N (flux n p)) (hf : f.val ∈ squeezedSinglets h p) :
    H0 p g (physicalEquiv _ _ f) = 0 :=
  (H0_relative_iff p g hg f).mpr (squeezed_relative h hn hp hf)

/-- This inclusion needs no dimension estimate or nonzero projected state. -/
theorem squeezed_le_algebraic (h : N+1 = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    squeezedSinglets h p ≤ algebraicZeroSpace N n p h := by
  intro f hf
  have hdata := ((squeezed_iff h f).mp hf).1
  let F : FluxSpace N (flux n p) := ⟨f,supported_degree h hn hp hdata.2⟩
  have hg : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 0 < (1 : ℝ) := fun _ _ _ => zero_lt_one
  exact physical_zero_algebraic h (fun _ => 1) hg F hdata.1
    (squeezed_physical h hn hp (fun _ => 1) hg F hf)

end FQHEResearch.JainA08Forward
