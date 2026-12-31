import FQHEResearch.JainJK04ReducedPick
import FQHEResearch.JainA06PhysicalMinimum

namespace FQHEResearch.JainJK04ReducedRank
open JainA06 JainA07 JainA08Occupation JainA02PhysicalHilbert JainA02FluxBasis
open JainA01HighestProjection JainA02PhysicalAdjoint JainA02FluxOperators JainA02LadderAlgebra
open JainA01LocalRieszDirection JainJK02NormalizedMultiplet JainJK02RieszAt
open JainJK04Reduced JainJK04SignedRank

variable {k M : ℕ}

theorem multiplet_other_peak (q : Direction k M) {d : ℕ} {x : H k M}
    (hx : x∈peakSpace Finset.univ d) (hne : q.m≠d) : multipletOperator q x=0 := by
  rw [multipletOperator_pick,pick]
  apply Finset.sum_eq_zero
  intro s _
  rw [read_descendant,Pass.distinct q hx hne s,mul_zero,zero_div,zero_smul]

theorem descendant_inner_highest (q : Direction k M) {d : ℕ} {x : H k M}
    (hx : x∈peakSpace Finset.univ d) (s : ℕ) :
    @inner ℂ _ _ (descendant q (s+1)) x=0 := by
  change @inner ℂ _ _ (transport (lowerFlux Finset.univ) (descendant q s)) x=0
  rw [← transport_raise_adjoint,((peak_mem _ _ _).mp hx).1,inner_zero_right]

theorem multiplet_peak_line (q : Direction k M) {d : ℕ} {x : H k M}
    (hx : x∈peakSpace Finset.univ d) :
    multipletOperator q x∈Submodule.span ℂ ({q.v} : Set (H k M)) := by
  rw [multipletOperator_pick,pick]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · apply Submodule.mem_span_singleton.mpr
    refine ⟨read q x 0 / (((spin2 q).choose 0:ℂ)*Z q),?_⟩
    simp [divided,descendant,descent]
  · intro s _ hs
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs
    rw [read_descendant,descendant_inner_highest q hx,mul_zero,zero_div,zero_smul]

end FQHEResearch.JainJK04ReducedRank
