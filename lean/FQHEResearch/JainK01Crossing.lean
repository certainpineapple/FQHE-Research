import FQHEResearch.JainA09Rule

/-! Paper II, Appendix A3. A single pole test against an invariant
space detects the entire low angular filtration, including descendants
whose degree is larger than the pole degree. -/

namespace FQHEResearch.JainK01Crossing
open FQHEResearch
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02LadderAlgebra JainA02UnitaryHighestSpan JainA02PhysicalHilbert
open JainA02PhysicalRelative JainA01HighestProjection
open JainA09Invariant JainA09Pole JainA09Rule

variable {N M m t : ℕ} {S : Finset (Fin (N+1))} {W : Submodule ℂ (H N M)}
  {f : FluxSpace N M}

theorem recover_peak (hW : Invariant S W) (hr : raiseFlux S f = 0)
    (hz : zFlux S f = weightAt M S m • f) (r : ℕ)
    (hb : 2*m+r ≤ S.card*M) (h : physicalEquiv _ _ (descent (lowerFlux S) r f) ∈ W) :
    physicalEquiv _ _ f ∈ W := by
  induction r with
  | zero => exact h
  | succ r ih =>
    apply ih (by omega)
    have ha := hW.raise _ h
    rw [transport_apply,descend_raise _ _ _ (actual_flux_lie S) f _ hr hz,map_smul] at ha
    have he : weightAt M S m ≠ (r : ℂ) := by
      intro h'
      unfold weightAt at h'
      have ht : S.card*M = r + 2*m := by
        exact_mod_cast sub_eq_iff_eq_add.mp h'
      omega
    exact (Submodule.smul_mem_iff _ (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero r)
      (sub_ne_zero.mpr he))).mp ha

theorem accepted_eq (hW : Invariant S W) (ht : 2*t ≤ S.card*M) (o : Fin (N+1))
    (ho : o ∈ S) :
    accepted S t W = highRelativeSpan S (t+1) ⊔ W := by
  apply le_antisymm
  · apply invariant_induction (core_invariant _ _)
    intro f m _ hf hr hz r
    by_cases hm : t < m
    · exact (le_sup_left : highRelativeSpan S (t+1) ≤ _)
        (Submodule.subset_span ⟨f,m,r,hm,hr,hz,rfl⟩)
    have hx := descent_mem _ _ (core_invariant _ _).lower _ hf (t-m)
    rw [transported_descent] at hx
    have hp := Submodule.mem_comap.mp (core_le _ _ hx)
    rw [pole_weight _ (descendant_flux_weight S f m _ hz),if_pos (by omega)] at hp
    have hh := recover_peak hW hr hz (t-m) (by omega) hp
    rw [← transported_descent]
    exact (le_sup_right : W ≤ _) (descent_mem _ W hW.lower _ hh r)
  · apply le_core ((invariant_high ho (t+1)).sup hW)
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [Submodule.mem_comap,map_add,LinearMap.mem_ker.mp (pole_above S t hy),zero_add]
    exact stable_pole hW t z hz

theorem all_lower_poles (hW : Invariant S W) (ht : 2*t ≤ S.card*M) (o : Fin (N+1))
    (ho : o ∈ S) {r : ℕ} (hr : r ≤ t) :
    accepted S t W ≤ accepted S r W := by
  rw [accepted_eq hW ht o ho,accepted_eq hW (by omega : 2*r ≤ S.card*M) o ho]
  apply sup_le_sup_right
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨f,m,j,hm,hR,hZ,rfl⟩
  exact Submodule.subset_span ⟨f,m,j,by omega,hR,hZ,rfl⟩

end FQHEResearch.JainK01Crossing
