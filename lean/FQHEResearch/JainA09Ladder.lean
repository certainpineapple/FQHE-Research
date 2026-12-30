import FQHEResearch.JainA01HighestProjection

/-! Paper I, §26. Exact support and raising test along a physical
cluster multiplet, including the zero-spin endpoint. -/

namespace FQHEResearch.JainA09Ladder
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxDeficit
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA01HighestProjection

variable {N M m r t : ℕ} {S : Finset (Fin (N+1))} {v : FluxSpace N M}

theorem ladder_length (hv : v ≠ 0) (hR : raiseFlux S v = 0)
    (hZ : zFlux S v = weightAt M S m • v) :
    ∃ l : ℕ, S.card*M = 2*m + l ∧ descent (lowerFlux S) (l+1) v = 0 ∧
      ∀ a ≤ l, descent (lowerFlux S) a v ≠ 0 := by
  classical
  have hh : ∃ a, descent (lowerFlux S) a v = 0 := ⟨_,actual_lowering_nilpotent S v⟩
  let l := Nat.find hh - 1
  have hp : Nat.find hh ≠ 0 := by
    intro h
    have hz := Nat.find_spec hh
    rw [h] at hz
    exact hv hz
  have he : l+1 = Nat.find hh := by unfold l; omega
  have hend : descent (lowerFlux S) (l+1) v = 0 := he.symm ▸ Nat.find_spec hh
  have hn (a) (ha : a ≤ l) : descent (lowerFlux S) a v ≠ 0 :=
    fun h => by have := Nat.find_min' hh h; omega
  refine ⟨l,?_,hend,hn⟩
  have hw := first_zero_highest_integer _ _ _ (actual_flux_lie S) v _ hR hZ l (hn l le_rfl) hend
  unfold weightAt at hw
  have hc : ((S.card*M:ℕ):ℂ) = 2*(m:ℂ) + l := by linear_combination hw
  exact_mod_cast hc

theorem ladder_nonzero (hv : v ≠ 0) (hR : raiseFlux S v = 0)
    (hZ : zFlux S v = weightAt M S m • v) :
    descent (lowerFlux S) r v ≠ 0 ↔ 2*m + r ≤ S.card*M := by
  obtain ⟨l,he,hend,hn⟩ := ladder_length hv hR hZ
  refine ⟨fun h => ?_,fun h => hn r (by omega)⟩
  by_contra hlt
  have hle : l+1 ≤ r := by omega
  apply h
  clear h hlt
  induction r,hle using Nat.le_induction with
  | base => exact hend
  | succ r _ ih => rw [descent,ih,map_zero]

/-- For any t on the upper half of the weight diagram, *every*
multiplet with smaller initial degree meets t away from its peak. -/
theorem crossing_not_highest (hv : v ≠ 0) (hR : raiseFlux S v = 0)
    (hZ : zFlux S v = weightAt M S m • v) (hm : m < t) (ht : 2*t ≤ S.card*M) :
    zFlux S (descent (lowerFlux S) (t-m) v) =
      weightAt M S t • descent (lowerFlux S) (t-m) v ∧
    raiseFlux S (descent (lowerFlux S) (t-m) v) ≠ 0 := by
  constructor
  · simpa only [Nat.add_sub_of_le hm.le] using descendant_flux_weight S v m (t-m) hZ
  let a := t-m-1
  have ha : t-m = a+1 := by unfold a; omega
  rw [ha,descend_raise _ _ _ (actual_flux_lie S) v _ hR hZ]
  refine smul_ne_zero (mul_ne_zero ?_ (sub_ne_zero.mpr ?_))
    ((ladder_nonzero hv hR hZ).mpr (by omega))
  · exact_mod_cast Nat.succ_ne_zero a
  · intro he
    unfold weightAt at he
    have hc : ((S.card*M:ℕ):ℂ) = 2*(m:ℂ) + a := by linear_combination he
    have : S.card*M = 2*m + a := by exact_mod_cast hc
    omega

end FQHEResearch.JainA09Ladder
