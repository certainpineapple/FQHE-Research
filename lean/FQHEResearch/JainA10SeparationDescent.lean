import FQHEResearch.JainA10SeparationBlock
import FQHEResearch.JainA10SeparationSpan
import FQHEResearch.JainA05Cutoff

/-! Descending induction on relative angular momentum. The filtration
retains the input restriction W at every stage. -/

namespace FQHEResearch.JainA10Separation
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02HighestWeightDegree
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA02PhysicalH0 JainA05Cutoff

variable {q F e T m : ℕ} {W : Submodule ℂ (P q)} {A : Operator q F}

theorem vanish_step (hA : Rotational A) (hW : Invariant F W)
    (hhigh : VanishesFrom A W (m+1))
    (h : ∀ v : FluxSpace q F, v.val ∈ W → Channel m v → A v = 0) :
    VanishesFrom A W m := by
  intro f hf ho
  refine vanish_of_highest hA (hW.filtered m) ?_ f ⟨hf,ho⟩
  intro j v hv hj
  by_cases hn : v = 0
  · rw [hn,map_zero]
  have hm : m ≤ j := (highest_relative_iff _ 0 (Finset.mem_univ _)
    m j v hn hj.1 hj.2).mp hv.2
  rcases eq_or_lt_of_le hm with he | he
  · exact h v hv.1 (he.symm ▸ hj)
  · exact hhigh v hv.1 ((highest_relative_iff _ 0 (Finset.mem_univ _)
      (m+1) j v hn hj.1 hj.2).mpr he)

theorem descend_channels (hA : Rotational A) (hW : Invariant F W)
    (hc : ClosedUnderMultiplier W e) (ht : DiagonalTests A W T e)
    (hq : 1 ≤ q) (ha : T+q*((q+1)*e) ≤ F) (hb : (q+1)*((q+1)*e)+2*T ≤ (q+1)*F)
    (hcut : VanishesFrom A W (T+1)) (hm : m ≤ T+1) : VanishesFrom A W m := by
  induction hm using Nat.decreasingInduction with
  | self => exact hcut
  | of_succ m h ih =>
    exact vanish_step hA hW ih (single_channel hA hW hc ht hq ha hb (Nat.le_of_lt_succ h) ih)

/-- Full separation on an invariant local input subspace. Only the
input cutoff is needed, with no condition on multiplicity matrices. -/
theorem vanish_of_tests (hA : Rotational A) (hW : Invariant F W)
    (hc : ClosedUnderMultiplier W e) (ht : DiagonalTests A W T e)
    (hq : 1 ≤ q) (ha : T+q*((q+1)*e) ≤ F) (hb : (q+1)*((q+1)*e)+2*T ≤ (q+1)*F)
    (hcut : VanishesFrom A W (T+1)) (f : FluxSpace q F) (hf : f.val ∈ W) : A f = 0 := by
  apply descend_channels hA hW hc ht hq ha hb hcut (Nat.zero_le _) f hf
  rw [JainA02RelativeOrderExact.relative_order_iff]
  exact JainA02RelativeOrderExact.order_any _ _

theorem vanish_from_truncated (ht : Truncated Finset.univ T (transport A)) :
    VanishesFrom A W (T+1) := by
  intro f _ hf
  have he := ht (physicalEquiv q F f)
    ((lowProjector_zero_iff _ 0 (Finset.mem_univ _) _ f).mpr hf)
  rw [transport_apply] at he
  exact (physicalEquiv q F).injective (he.trans (map_zero _).symm)

end FQHEResearch.JainA10Separation
