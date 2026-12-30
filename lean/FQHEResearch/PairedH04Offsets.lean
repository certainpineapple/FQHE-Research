import FQHEResearch.PairedH04Triple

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

theorem site_eq (k : ℕ) (i j : Fin 6) : site k i = site k j ↔ i = j :=
  (site_inj k).eq_iff

noncomputable def Four.rest (v : Four k p) : Fin (N k+1) →₀ ℕ :=
  ((v.d.erase (site k 1)).erase (site k 2)).erase (site k 3)

theorem rest_zero (v : Four k p) :
    v.rest (site k 0) = 0 ∧ v.rest (site k 1) = 0 ∧ v.rest (site k 2) = 0 ∧ v.rest (site k 3) = 0 := by
  norm_num [Four.rest,Finsupp.erase_apply,site_eq,v.h₀]

noncomputable def offset (v : Four k p) (a b : ℕ) : Fin (N k+1) →₀ ℕ :=
  Finsupp.single (site k 2) a + (Finsupp.single (site k 3) b + v.rest)

theorem offset_degree (v : Four k p) (a b : ℕ) :
    subsetDegree (firstThree k) (offset v a b) = a := by
  obtain ⟨h0,h1,h2,_⟩ := rest_zero v
  simp [firstThree,subsetDegree,offset,Finsupp.single_apply,site_eq,h0,h1,h2]

noncomputable def raised (r : ℕ) (d : Fin (N k+1) →₀ ℕ) :=
  Finsupp.single (site k 1) r + (Finsupp.single (site k 2) r + (Finsupp.single (site k 3) r +
    (Finsupp.single (site k 2) r + (Finsupp.single (site k 3) r + d))))

theorem four_power (hp : 0 < p) (v : Four k p) (a : Bool) :
    v.power a = raised (k:=k) (p-1)
      (if a then Finsupp.single (site k 2) 1 + (Finsupp.single (site k 3) (p-1) + offset v 2 3)
       else Finsupp.single (site k 3) (p-1) + offset v 2 4) := by
  obtain ⟨h0,h1,h2,h3⟩ := rest_zero v
  ext j
  by_cases ha : j = (site k 1)
  · subst j
    cases a <;> simp (config := {decide := true}) [Four.power,raised,offset,Finsupp.single_apply,site_eq,v.h₁,h1]
  by_cases hb : j = (site k 2)
  · subst j
    cases a <;> simp (config := {decide := true}) [Four.power,raised,offset,Finsupp.single_apply,site_eq,v.h₂,h2] <;> omega
  by_cases hc : j = (site k 3)
  · subst j
    cases a <;> simp (config := {decide := true}) [Four.power,raised,offset,Finsupp.single_apply,site_eq,v.h₃,h3] <;> omega
  cases a <;> simp [Four.power,raised,offset,Finsupp.single_apply,Four.rest,
    Finsupp.erase_apply,ha,hb,hc,Ne.symm ha,Ne.symm hb,Ne.symm hc]

private theorem strip {n : ℕ} {a b : Fin (n+1)} (h : a ≠ b) (r : ℕ) (d : Fin (n+1) →₀ ℕ)
    (Q : P n) (hd : d a = 0) :
    coeff (Finsupp.single b r + d) ((X b-X a)^r*Q) = coeff d Q :=
  edge_first d (order_any {a} Q) (by simp [subsetDegree,hd]) (by simp) (by simp [h.symm]) _

theorem peel (Q : P (N k)) (r : ℕ) (d : Fin (N k+1) →₀ ℕ)
    (h0 : d (site k 0) = 0) (h1 : d (site k 1) = 0) :
    coeff (raised (k:=k) r d) (innerFour k^r*Q) = coeff d ((X (site k 3)-X (site k 2))^r*Q) := by
  simp only [raised,innerFour,mul_pow,mul_assoc]
  rw [strip ((site_inj k).ne (show (0 : Fin 6) ≠ 1 by decide)),
      strip ((site_inj k).ne (show (0 : Fin 6) ≠ 2 by decide)),
      strip ((site_inj k).ne (show (0 : Fin 6) ≠ 3 by decide)),
      strip ((site_inj k).ne (show (1 : Fin 6) ≠ 2 by decide)),
      strip ((site_inj k).ne (show (1 : Fin 6) ≠ 3 by decide))]
  all_goals simp (config := {decide := true}) [Finsupp.single_apply,site_eq,h0,h1]

end FQHEResearch.PairedH04
