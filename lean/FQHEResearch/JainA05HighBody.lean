import FQHEResearch.JainA05Cutoff
import FQHEResearch.JainA08GraphSqueezing
import FQHEResearch.JainA08GraphCoordinates

/-! Paper I, §8. All body orders at least six disappear below
the common cutoff 15p+3. No positivity, uniformity or fixed maximal body
order is needed for this part of the argument. -/

namespace FQHEResearch.JainA05HighBody
open FQHEResearch.JainA05Cutoff
open FQHEResearch.JainA08AllOrders
open FQHEResearch.JainA08Graph
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainActualSubsetDegree

variable {N n p T : ℕ}

theorem minimum_six (hp : 1 ≤ p) {s : ℕ} (hs : 6 ≤ s) :
    15*p + 3 ≤ subsetMinimum p s - s := by
  rw [order_formula p s hp (by omega)]
  have hc : 15 ≤ s.choose 2 := Nat.choose_le_choose 2 hs
  have h₁ := Nat.mul_le_mul_left (p-1) hc
  have h₂ : 3 ≤ s/2 := by omega
  have h₃ : 18 ≤ 3*(s/2)*(s/2-1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 h₂) (by omega : 2 ≤ s/2-1)
  have h₄ : 27 ≤ 3*(s/2)*(s/2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 h₂) h₂
  split <;> omega

/-- Directly on every member of the original polynomial kernel. -/
theorem kernel_order (hN : N+1 = 2*n) (hp : 1 ≤ p) {f : P N}
    (hf : f ∈ algebraicZeroSpace N n p hN) (S : ParticleSet N) (o : Fin (N+1))
    (ho : o ∈ S) (hS : 2 ≤ S.card) :
    f ∈ relativeIdeal o S (subsetMinimum p S.card - S.card) := by
  have he : f = _ := graph_expansion hp (⟨f,hf⟩ : algebraicZeroSpace N n p hN)
  rw [he]
  apply Submodule.sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (state_all_orders (frame hN i) p hp S o ho hS)

/-- In the physical Hilbert space this holds for any linear map with
input cutoff T, including arbitrary mixing among low multiplets. -/
theorem high_body_zero (hN : N+1 = 2*n) (hp : 1 ≤ p) (hT : T < 15*p+3)
    (g : ℕ → ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j)
    (f : FluxSpace N (JainA08Root.flux n p)) (hstat : Statistics p f.val)
    (hz : H0 p g (physicalEquiv _ _ f) = 0)
    (S : ParticleSet N) (hS : 6 ≤ S.card) (A : SphereOp N (JainA08Root.flux n p))
    (hA : Truncated S T A) : A (physicalEquiv _ _ f) = 0 := by
  obtain ⟨o,ho⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hf := physical_zero_algebraic hN g hg f hstat hz
  have ho' := kernel_order hN hp hf S o ho (by omega)
  exact hA _ (low_zero_mono S (hT.trans_le (minimum_six hp hS)) _
    ((lowProjector_zero_iff S o ho _ f).mpr ho'))

end FQHEResearch.JainA05HighBody
