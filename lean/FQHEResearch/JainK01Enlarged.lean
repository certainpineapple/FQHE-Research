import FQHEResearch.JainK01Spectator

/-! Paper II, Appendix A3. The k-particle determinant condition
is invariant for the action on a group enlarged by one particle. -/

namespace FQHEResearch.JainK01Enlarged
open FQHEResearch
open JainK01Tensor JainK01Spectator JainK01Invariant
open JainA02RelativeIdeal JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen
open JainA02PhysicalHilbert JainA09Tensor JainA09Invariant

variable {N k M p : ℕ} {J : Type} [Fintype J]
  {S : Finset (Index N)} {i : Index N} (e : Index N ≃ Index k ⊕ J)

theorem raise_insert (hi : i ∉ S) (f : FluxSpace N M) :
    raiseFlux (insert i S) f = raiseFlux {i} f + raiseFlux S f := by
  apply Subtype.ext
  change clusterRaise (insert i S) f.val = clusterRaise {i} f.val + clusterRaise S f.val
  simp only [clusterRaise,vectorField,Finset.sum_insert hi,Finset.sum_singleton]

theorem lower_insert (hi : i ∉ S) (f : FluxSpace N M) :
    lowerFlux (insert i S) f = lowerFlux {i} f + lowerFlux S f := by
  apply Subtype.ext
  change clusterLower M (insert i S) f.val =
    clusterLower M {i} f.val + clusterLower M S f.val
  simp only [clusterLower,vectorField,Finset.sum_insert hi,Finset.sum_singleton]
  ring

theorem enlarged (hi : i ∉ cluster e) (hp : 1 ≤ p) :
    Invariant (insert i (cluster e)) (lifted e M p) := by
  obtain ⟨j,rfl⟩ := exterior_index e hi
  have h := lifted_invariant (M:=M) e hp
  let S := insert (JainK01Restriction.outside e j) (cluster e)
  have hr (x : H N M) (hx : x ∈ lifted e M p) :
      transport (raiseFlux S) x ∈ lifted e M p := by
    obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
    unfold S
    rw [transport_apply,raise_insert hi,map_add,← transport_apply (raiseFlux (cluster e))]
    exact Submodule.add_mem _ (exterior_raise e j hx) (h.raise _ hx)
  have hl (x : H N M) (hx : x ∈ lifted e M p) :
      transport (lowerFlux S) x ∈ lifted e M p := by
    obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
    unfold S
    rw [transport_apply,lower_insert hi,map_add,← transport_apply (lowerFlux (cluster e))]
    exact Submodule.add_mem _ (exterior_lower e j hx) (h.lower _ hx)
  refine ⟨hr,hl,?_⟩
  intro x hx
  rw [← (transport_lie _ _ _ (actual_flux_lie _)).RL x]
  exact Submodule.sub_mem _ (hr _ (hl _ hx)) (hl _ (hr _ hx))

end FQHEResearch.JainK01Enlarged
