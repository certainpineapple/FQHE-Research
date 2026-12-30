import FQHEResearch.PairedH01ClosedShell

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

/-- The first four labels carry the lowest pair and the common part
of the next two powers. All other exponents are unrestricted. -/
structure Four (k p : ℕ) where
  d : Fin (N k+1) →₀ ℕ
  h₀ : d (site k 0) = 0
  h₁ : d (site k 1) = p-1
  h₂ : d (site k 2) = 2*p
  h₃ : d (site k 3) = 2*p

variable {k p : ℕ}

noncomputable def Four.power (v : Four k p) (a : Bool) : Fin (N k+1) →₀ ℕ :=
  if a then Finsupp.single (site k 2) 1 + (Finsupp.single (site k 3) p + v.d)
  else Finsupp.single (site k 3) (p+1) + v.d

noncomputable def coefficient {n : ℕ} (d : Fin (n+1) →₀ ℕ) : Module.Dual ℂ (P n) where
  toFun := coeff d
  map_add' := coeff_add d
  map_smul' := by simp [coeff_smul]

/-- The electronic D operation of (K.4) at the second pair. -/
noncomputable def fourTest (v : Four k p) : Module.Dual ℂ (P (N k)) :=
  coefficient (v.power true) + ((p:ℂ)+1) • coefficient (v.power false)

theorem four_degree (hp : 0 < p) (v : Four k p) (a : Bool) :
    (∑ i : Fin 4, v.power a (site k (Fin.castLE (by decide) i))) = 6*(p-1)+6 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  change v.power a (site k 0) + (v.power a (site k 1) + (v.power a (site k 2) +
    v.power a (site k 3))) = _
  cases a <;> norm_num [Four.power,Finsupp.single_apply,(site_inj k).eq_iff,
    v.h₀,v.h₁,v.h₂,v.h₃, show (3 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 1 by decide,
    show (3 : Fin 6) ≠ 2 by decide, show (2 : Fin 6) ≠ 0 by decide,
    show (2 : Fin 6) ≠ 1 by decide, show (2 : Fin 6) ≠ 3 by decide] <;> omega

theorem four_paired (hp : 0 < p) (v : Four k p) :
    fourTest v (paired k p) = 0 := by
  let S : Finset (Fin (N k+1)) := {site k 0, site k 1}
  have hs : S.card = 2 := by norm_num [S, (site_inj k).eq_iff]
  have ha : site k 2 ∉ S := by simp [S, (site_inj k).eq_iff]
  have hb : site k 3 ∉ S := by simp [S, (site_inj k).eq_iff]
  have hab : (site k 2).val < (site k 3).val := by change 2 < 3; decide
  have hd : subsetDegree S v.d = p-1 := by
    simp [S, subsetDegree, (site_inj k).eq_iff,v.h₀,v.h₁]
  change coeff (v.power true) (paired k p) + ((p:ℂ)+1) * coeff (v.power false) (paired k p) = _
  rw [paired,coeff_sum,coeff_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun I _ => term_cancel p hp I hs ha hb hab v.d hd v.h₂ v.h₃

end FQHEResearch.PairedH04
