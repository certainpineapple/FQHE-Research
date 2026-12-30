import FQHEResearch.ChargedB06Invariant

/-! No omitted angular momenta. The same lower bound applies to
every surviving monomial, before any highest-weight hypothesis. -/

open MvPolynomial Module
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert
open JainA02HighestWeightDegree JainA02OriginalSinglet JainA02RelativeOrderExact
open JainA02TargetClusterOrder JainA02PhysicalDelta JainA05LocalKernel
open JainA09Invariant JainA09Multiplets
open SingleHole (kernel)

variable {N M p d : ℕ} {g : ℕ → ℝ} {g6 : ℝ}

theorem minimum (hp : 1 ≤ p) (hn : N+1 ≤ 8) {v : P N} (hv : v ∈ K N p) :
    orderAtLeast Finset.univ (shift N p + lower (N+1)) v := by
  obtain ⟨u,hu,hr⟩ := K_division hp hv
  rw [hu]
  apply order_mul
  · have h := origin_of_relative Finset.univ (0 : Fin (N+1)) (Finset.mem_univ _)
      (Delta_pow_relative_order _ _ (Finset.mem_univ _) (p-1))
    simpa only [shift, Finset.card_univ, Fintype.card_fin] using h
  · intro a ha
    have h := Radial.subset_floor hn hr a ha Finset.univ_nonempty
    simpa only [Finset.card_univ, Fintype.card_fin] using h

theorem peak_zero (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
    (hp : 1 ≤ p) (hn : N+1 ≤ 8) (hd : d < shift N p + lower (N+1)) :
    peaks (kernel N M p g g6) d = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨w,rfl⟩ := (physicalEquiv _ _).surjective x
  obtain ⟨hu,_,he⟩ := (peak_mem _ _ _).mp hx
  have ho := minimum hp hn ((SingleHole.kernel_iff hg hg6 _).mp hu).1
  have hz : w = 0 := by
    apply Subtype.ext
    ext a
    rw [Submodule.coe_zero,coeff_zero]
    by_contra ha
    exact (Nat.not_le_of_gt hd) ((ho a ha).trans_eq (euler_eigen_degree _ _ _ he a ha))
  rw [hz,(physicalEquiv N M).map_zero]
  exact Submodule.zero_mem _

theorem window (U : Submodule ℂ (H N M)) (hU : Invariant Finset.univ U)
    (b k : ℕ) (he : (N+1)*M = 2*(b+k))
    (hz : ∀ d < b, peaks U d = ⊥) :
    finrank ℂ U = ∑ i ∈ Finset.range (k+1), (2*(k-i)+1) * finrank ℂ (peaks U (b+i)) := by
  rw [multiplet_dimension hU,Finset.card_univ,Fintype.card_fin,he,
    show 2*(b+k)/2+1 = b+(k+1) by omega,Finset.sum_range_add]
  have hl : ∑ i ∈ Finset.range b, (2*(b+k)-2*i+1)*finrank ℂ (peaks U i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hz i (Finset.mem_range.mp hi),finrank_bot,mul_zero]
  erw [hl,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [show 2*(b+k)-2*(b+i)+1 = 2*(k-i)+1 by omega]

end FQHEResearch.ChargedB06
