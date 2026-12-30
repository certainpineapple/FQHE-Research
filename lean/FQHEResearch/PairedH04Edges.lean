import FQHEResearch.PairedH04SevenLabels
import FQHEResearch.JainA02AllHigher

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.PairedH01
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainActualPartial

open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02Eq14Factors
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA08OriginOrder


variable {k p : ℕ}

/-- Index of the first exterior label after the H01 six-body block. -/
def Seven.pos (s : Seven k p) : Fin (N k+1) :=
  particleEquiv (k+3) (seventh (by have := s.hk; omega : 4 ≤ k+3)).val

theorem Seven.pos_val (s : Seven k p) : s.pos.val = 6 := rfl

def sixSet (k : ℕ) : Finset (Fin (N k+1)) := Finset.univ.map ⟨site k,site_inj k⟩

theorem sixSet_card (k : ℕ) : (sixSet k).card = 6 := by simp [sixSet]

theorem site_val (k : ℕ) (i : Fin 6) : (site k i).val = i.val := insideFrame_label _ i

theorem sixSet_mem (a : Fin (N k+1)) : a ∈ sixSet k ↔ a.val < 6 := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
    change site k i = a at hi
    rw [← hi,site_val]
    exact i.isLt
  · intro h
    refine Finset.mem_map.mpr ⟨⟨a.val,h⟩,Finset.mem_univ _,?_⟩
    exact Fin.ext (site_val k ⟨a.val,h⟩)

theorem outside_six (s : Seven k p) : s.pos ∉ sixSet k := by
  rw [sixSet_mem,s.pos_val]
  exact Nat.lt_irrefl _

noncomputable def insideSix (k : ℕ) : P (N k) :=
  ∏ e ∈ (Finset.univ : Finset (Edge (N k))).filter (fun e => e.val.2.val < 6),
    JainDifferencePrime.difference e.val.1 e.val.2

noncomputable def across (s : Seven k p) : P (N k) :=
  ∏ a ∈ sixSet k, (X s.pos-X a)

/-- Δ₇ = cross · Δ₆ divides the full statistics factor without using
any differences involving labels outside this cluster. -/
theorem seven_dvd (s : Seven k p) : across s * insideSix k ∣ Delta (N k) := by
  let E : Fin 6 ↪ Edge (N k) :=
    ⟨fun i => ⟨(site k i,s.pos), by
      change (site k i).val < s.pos.val
      rw [site_val,s.pos_val]
      exact i.isLt⟩, fun i j h => site_inj k (congrArg (fun e : Edge (N k) => e.val.1) h)⟩
  let I := (Finset.univ : Finset (Edge (N k))).filter (fun e => e.val.2.val < 6)
  let J := Finset.univ.map E
  let f := fun e : Edge (N k) => JainDifferencePrime.difference (R:=ℂ) e.val.1 e.val.2
  have hd : Disjoint J I := by
    apply Finset.disjoint_left.mpr
    intro e he h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
    have hi : s.pos.val < 6 := (Finset.mem_filter.mp h).2
    rw [s.pos_val] at hi
    exact Nat.lt_irrefl _ hi
  have he : across s = ∏ e ∈ J, f e := by
    unfold across sixSet J
    rw [Finset.prod_map,Finset.prod_map]
    rfl
  change across s * (∏ e ∈ I, f e) ∣ ∏ e, f e
  rw [he,← Finset.prod_union hd]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

end FQHEResearch.PairedH04
