import FQHEResearch.JainA01OriginalLocalBinding

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA01OriginalLocalBinding
open FQHEResearch.JainA01LocalRieszDirection
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA03PhysicalCusp
open FQHEResearch.JainOrderedParticle
open FQHEResearch.JainSixVandermondeSplit
open FQHEResearch.JainSixSlaterSplit
open FQHEResearch.JainSixExplicitFrames
open FQHEResearch.JainA02HighestWeightDegree

/-- The six original particle labels, before spectator extraction. -/
def site (k : ℕ) (i : Fin 6) : Fin (N k+1) :=
  particleEquiv (k+3) (insideFrame (by omega : 3 ≤ k+3) i).val

theorem site_inj (k : ℕ) : Function.Injective (site k) := by
  intro i j h
  exact (insideFrame (by omega : 3 ≤ k+3)).injective
    (Subtype.ext ((particleEquiv (k+3)).injective h))

noncomputable def label (k p : ℕ) (m : Block (k+3) false → ℕ) (a b : Bool) :
    Fin (N k+1) →₀ ℕ :=
  Finsupp.mapDomain (particleEquiv (k+3)) (fullLabel k p m a b)

theorem label_at (k p : ℕ) (m : Block (k+3) false → ℕ) (a b : Bool) (j : Fin (k+3) × Bool) :
    label k p m a b (particleEquiv (k+3) j) = fullLabel k p m a b j :=
  Finsupp.mapDomain_apply (particleEquiv (k+3)).injective (fullLabel k p m a b) j

theorem label_site (k p : ℕ) (m : Block (k+3) false → ℕ) (a b : Bool) (i : Fin 6) :
    label k p m a b (site k i) = label16 p a b i := by
  unfold site
  rw [label_at, fullLabel_inside]

theorem label_agree (k p : ℕ) (m : Block (k+3) false → ℕ) (i : Fin (N k+1))
    (hi : i ≠ site k 2) (hj : i ≠ site k 3) :
    label k p m true true i = label k p m false true i := by
  obtain ⟨j,rfl⟩ := (particleEquiv (k+3)).surjective i
  by_cases h : sixCols j = true
  · obtain ⟨s,hs⟩ := (insideFrame (by omega : 3 ≤ k+3)).surjective ⟨j,h⟩
    have he : particleEquiv (k+3) j = site k s :=
      congrArg (particleEquiv (k+3)) (congrArg Subtype.val hs.symm)
    rw [he] at hi hj ⊢
    rw [label_site,label_site]
    fin_cases s <;> first | rfl | exact (hi rfl).elim | exact (hj rfl).elim
  · have hf : sixCols j = false := by cases he : sixCols j <;> simp_all
    rw [label_at, label_at]
    exact (fullLabel_outside k p m true true ⟨j,hf⟩).trans
      (fullLabel_outside k p m false true ⟨j,hf⟩).symm

theorem split_labels (k p : ℕ) (m : Block (k+3) false → ℕ) :
    ∃ d : Fin (N k+1) →₀ ℕ,
      label k p m false true = Finsupp.single (site k 3) (p+1) + d ∧
      label k p m true true = Finsupp.single (site k 2) 1 + (Finsupp.single (site k 3) p + d) ∧
      d (site k 0) = 0 ∧ d (site k 1) = p-1 ∧ d (site k 2) = 2*p ∧ d (site k 3) = 2*p := by
  let d := label k p m false true - Finsupp.single (site k 3) (p+1)
  have hn : site k 2 ≠ site k 3 := (site_inj k).ne (by decide)
  have hd (i : Fin (N k+1)) (hi : i ≠ site k 3) :
      d i = label k p m false true i := by
    simp [d, Finsupp.single_apply, Ne.symm hi]
  have hd3 : d (site k 3) = 2*p := by
    simp only [d, Finsupp.tsub_apply, label_site, Finsupp.single_eq_same]
    change 3*p+1-0-(p+1) = 2*p
    omega
  refine ⟨d, ?_, ?_, ?_, ?_, ?_, hd3⟩
  · ext i
    by_cases hi : i = site k 3
    · subst i
      rw [Finsupp.add_apply, Finsupp.single_eq_same, hd3, label_site]
      change 3*p+1-0 = p+1+2*p
      omega
    · simp [hd i hi, Finsupp.single_apply, Ne.symm hi]
  · ext i
    by_cases hi : i = site k 3
    · subst i
      simp only [Finsupp.add_apply, Finsupp.single_apply, hn, if_false, if_true, hd3, label_site]
      change 3*p+1-1 = 0+(p+2*p)
      omega
    by_cases hj : i = site k 2
    · subst i
      simp only [Finsupp.add_apply, Finsupp.single_apply, hn.symm, if_false, if_true,
        hd _ hn, label_site]
      change 2*p+1 = 1+(0+(2*p+0))
      omega
    simp [hd i hi, Finsupp.single_apply, Ne.symm hi, Ne.symm hj, label_agree k p m i hj hi]
  all_goals rw [hd _ ((site_inj k).ne (by decide)), label_site]; rfl

end FQHEResearch.PairedH01
