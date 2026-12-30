import FQHEResearch.JainA05Uniform
import FQHEResearch.JainA10SeparationInvariant

/-! Paper II, (C.1) and (C.8). A local matrix can have arbitrary
output. Only its action on highest inputs in U is needed. -/

namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert JainA02PhysicalRelative
open JainA05LocalRows JainA05RankStability.Exterior JainA05Uniform JainA05Cutoff
open JainA10Separation

variable {k F p n u T : ℕ} {A : Operator k F}

theorem local_zero_of_highest (hp : 1 ≤ p) (hA : Rotational A)
    (hh : ∀ m, ∀ v : FluxSpace k F, v.val ∈ U k p → Channel m v → A v = 0)
    (f : FluxSpace k F) (hf : f.val ∈ U k p) : A f = 0 :=
  vanish_of_highest hA (U_invariant k F hp) hh f hf

theorem local_zero_of_cutoff (hp : 1 ≤ p) (hA : Rotational A)
    (hc : Truncated Finset.univ T (transport A))
    (hh : ∀ m ≤ T, ∀ v : FluxSpace k F, v.val ∈ U k p → Channel m v → A v = 0)
    (f : FluxSpace k F) (hf : f.val ∈ U k p) : A f = 0 := by
  refine local_zero_of_highest hp hA ?_ f hf
  intro m v hv hm
  by_cases ht : m ≤ T
  · exact hh m ht v hv hm
  by_cases hn : v = 0
  · rw [hn,map_zero]
  exact vanish_from_truncated hc v hv ((highest_relative_iff Finset.univ 0
    (Finset.mem_univ _) (T+1) m v hn hm.1 hm.2).mpr (by omega))

theorem spectator_zero (e : Split n u k) (hp : 1 ≤ p) (hA : Rotational A)
    (hc : Truncated Finset.univ T (transport A))
    (hh : ∀ m ≤ T, ∀ v : FluxSpace k F, v.val ∈ U k p → Channel m v → A v = 0)
    (f : FluxSpace n F) (hf : f.val ∈ U n p) (d : Exp u) :
    A (restrictFlux e d f) = 0 :=
  local_zero_of_cutoff hp hA hc hh _ (coefficient_U e d hp hf)

end FQHEResearch.ChargedC01
