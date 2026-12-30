import FQHEResearch.PairedH04Four
import FQHEResearch.PairedH01Projective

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


variable {k p : ℕ} (m : Block (k+3) false → ℕ)

theorem off_pair (i : Fin (N k+1)) (hi : i ≠ site k 2) (hj : i ≠ site k 3) :
    label k p m true false i = label k p m false false i := by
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
    exact (fullLabel_outside k p m true false ⟨j,hf⟩).trans
      (fullLabel_outside k p m false false ⟨j,hf⟩).symm

/-- With the next pair in R, the two labels in A are precisely
the first two entries of the DR operation with arbitrary spectators. -/
theorem four_labels (p : ℕ) :
    ∃ v : Four k p, v.power true = label k p m true false ∧
      v.power false = label k p m false false := by
  let d := label k p m false false - Finsupp.single (site k 3) (p+1)
  have hn : site k 2 ≠ site k 3 := (site_inj k).ne (by decide)
  have hd (i : Fin (N k+1)) (hi : i ≠ site k 3) :
      d i = label k p m false false i := by
    simp [d,Finsupp.single_apply,Ne.symm hi]
  have hd3 : d (site k 3) = 2*p := by
    simp only [d,Finsupp.tsub_apply,label_site,Finsupp.single_eq_same]
    change 3*p+1-0-(p+1) = 2*p
    omega
  have h0 : d (site k 0) = 0 := by rw [hd _ ((site_inj k).ne (by decide)),label_site]; rfl
  have h1 : d (site k 1) = p-1 := by rw [hd _ ((site_inj k).ne (by decide)),label_site]; rfl
  have h2 : d (site k 2) = 2*p := by rw [hd _ hn,label_site]; rfl
  refine ⟨⟨d,h0,h1,h2,hd3⟩,?_,?_⟩
  · change Finsupp.single (site k 2) 1 + (Finsupp.single (site k 3) p + d) = _
    ext i
    by_cases hi : i = site k 3
    · subst i
      simp only [Finsupp.add_apply,Finsupp.single_apply,hn,if_false,if_true,hd3,label_site]
      change 0+(p+2*p) = 3*p+1-1
      omega
    by_cases hj : i = site k 2
    · subst i
      simp only [Finsupp.add_apply,Finsupp.single_apply,hn.symm,if_false,if_true,h2,label_site]
      change 1+(0+2*p) = 2*p+1
      omega
    simp [hd i hi,Finsupp.single_apply,Ne.symm hi,Ne.symm hj,off_pair m i hj hi]
  · change Finsupp.single (site k 3) (p+1) + d = _
    ext i
    by_cases hi : i = site k 3
    · subst i
      rw [Finsupp.add_apply,Finsupp.single_eq_same,hd3,label_site]
      change p+1+2*p = 3*p+1-0
      omega
    · simp [hd i hi,Finsupp.single_apply,Ne.symm hi]

theorem four_implies_RR (hp : 0 < p) (w : W k p)
    (h : ∀ v : Four k p, fourTest v (particleComplexEquiv (k+2) w.val) = 0) :
    measureA k p m w = 0 := by
  obtain ⟨v,ha,hb⟩ := four_labels m p
  let f := toFlux k p hp w
  have he (a : Bool) : coeff (label k p m a false) f.val = coeffW k p m a false w :=
    (coeffW_transport k p w f rfl m a false).symm
  have hz := h v
  change coeff (v.power true) f.val + ((p:ℂ)+1) * coeff (v.power false) f.val = 0 at hz
  rw [ha,hb,he,he] at hz
  have hh := (prefix_coordinates k p hp m w).2.2.1
  simp [JainA01PhysicalSpectatorRows.prefixCoeff,JainRDInternalCoordinates.localRD] at hh
  unfold measureA at *
  linear_combination (1/4)*hh - (1/4)*hz

end FQHEResearch.PairedH04
