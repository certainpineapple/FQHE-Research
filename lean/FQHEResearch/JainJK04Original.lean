import FQHEResearch.JainJK04Budget

open scoped BigOperators
namespace FQHEResearch.JainJK04Original
open JainA06 JainA08Occupation JainA02PhysicalH0 JainA02PhysicalHilbert JainA02FluxBasis
open JainA02OriginalEq13 JainJK02LiteralHamiltonian
open JainJK04Reduced JainJK04SignedTotal JainJK04SignedRank

/-- Direct signed-kernel comparison against the literal model.
The original condition at every particle number in particular
contains these five tests at one common flux, with the same
net rotational local operators and constant term removed. -/
theorem literal_signed_minimum (r : ℕ) (hr : 0<r) (t : ℝ) (ht : 3≤t) (hu : t≤4)
    (A : LocalFamily (flux 0 (2*r))) (V : ℕ→ℕ→ℝ) (g6 : ℝ)
    (hV : ∀ j,2≤j→j≤5→∀ a<cutoff (2*r) j,0<V j a) (h6 : 0<g6)
    (h : ∀ n,1≤n→n≤5→∀ f : FluxSpace n (flux 0 (2*r)),Statistics (2*r) f.val→
      (totalAction A (physicalEquiv n _ f)=0 ↔ literalH (2*r) (t:ℂ) V g6 (physicalEquiv n _ f)=0))
    (L : Finset (ℕ×ℕ)) (hL : ∀ n d,(n,d)∉L→blockRank (2*r) A n d=0) :
    r+3≤∑ a∈L,blockRank (2*r) A a.1 a.2 := by
  apply signed_rank_lower r hr t ht hu A _ L hL
  intro n hn hn5 f hs
  exact (h n hn hn5 f hs).trans (literalAt_levels (2*r) (t:ℂ) V g6 hV h6 f)

/-- The positive list gives exactly the manuscript's four
directions at p=2, in particles/sign convention n+1. -/
theorem two_fifths_list (M : ℕ) (t : ℂ) (i : Index 2) :
    ((reducedAt (by decide : 1≤2) M t i).k,
      (reducedAt (by decide : 1≤2) M t i).dir.m)∈
      ({(2,3),(3,10),(4,20),(5,33)} : Finset (ℕ×ℕ)) := by
  rw [JainJK04Budget.reducedAt_label]
  rcases i with i|i
  · exact Fin.elim0 i
  · fin_cases i <;> decide

end FQHEResearch.JainJK04Original
