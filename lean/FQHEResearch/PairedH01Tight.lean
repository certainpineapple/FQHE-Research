import FQHEResearch.PairedH01Order

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA02AlgebraicZeroUpper
open FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02DeltaRelativeMinimum
open FQHEResearch.JainA02OffsetScaling
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02TargetClusterOrder
open FQHEResearch.JainA08OriginOrder
open FQHEResearch.JainA02HighestWeightDegree
open FQHEResearch.JainA02Eq14Factors

variable {m : ℕ} {a b : Fin (m+1)} {S : Finset (Fin (m+1))}

theorem term_bound (p : ℕ) (I : Finset (Fin (m+1))) (d : Fin (m+1) →₀ ℕ)
    (hd : coeff d (pairTerm p I) ≠ 0) (S : Finset (Fin (m+1))) (hs : 0 < S.card) :
    (p-1)*S.card.choose 2 + cost S.card (S ∩ I).card ≤ subsetDegree S d := by
  obtain ⟨o,ho⟩ := Finset.card_pos.mp hs
  exact relative_to_origin ho (term_order p S I o ho) d hd

theorem term_triple (p : ℕ) (hp : 0 < p) (I : Finset (Fin (m+1))) (hs : S.card = 3) :
    orderAtLeast S (3*p-1) (pairTerm p I) := by
  intro d hd
  have h := term_bound p I d hd S (by omega)
  have hj := Finset.card_le_card (show S ∩ I ⊆ S from Finset.inter_subset_left)
  rw [hs] at hj
  have h' : 2 ≤ cost 3 (S ∩ I).card := by
    generalize (S ∩ I).card = j at *
    interval_cases j <;> decide
  rw [hs, show Nat.choose 3 2 = 3 by decide] at h
  omega

theorem term_five (p : ℕ) (hp : 0 < p) (I : Finset (Fin (m+1))) (hs : S.card = 5) :
    orderAtLeast S (10*p+2) (pairTerm p I) := by
  intro d hd
  have h := term_bound p I d hd S (by omega)
  have hj := Finset.card_le_card (show S ∩ I ⊆ S from Finset.inter_subset_left)
  rw [hs] at hj
  have h' : 12 ≤ cost 5 (S ∩ I).card := by
    generalize (S ∩ I).card = j at *
    interval_cases j <;> decide
  rw [hs, show Nat.choose 5 2 = 10 by decide] at h
  omega

theorem same_group_dvd (p : ℕ) (hp : 0 < p) (I : Finset (Fin (m+1)))
    (ha : a ∉ I) (hb : b ∉ I) (hab : a.val < b.val) :
    (X b-X a)^(p+1) ∣ pairTerm p I := by
  have hD : (X b-X a) ∣ Delta m := by
    let e : Edge m := ⟨(a,b),hab⟩
    unfold Delta
    rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ e)]
    exact dvd_mul_right (JainDifferencePrime.difference (R:=ℂ) e.val.1 e.val.2) _
  have h := squareDelta_dvd Iᶜ (Finset.mem_compl.mpr ha) (Finset.mem_compl.mpr hb)
    (show a ≠ b from ne_of_lt hab)
  rw [show p+1 = (p-1)+2 by omega, pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd hD _) (dvd_mul_of_dvd_right h _)

/-- Saturation at both the two- and four-electron prefixes forces
the second pair to lie entirely in the group with exponent two. -/
theorem tight_dvd (p : ℕ) (hp : 0 < p) (I : Finset (Fin (m+1)))
    (hs : S.card = 2) (ha : a ∉ S) (hb : b ∉ S) (hab : a.val < b.val)
    (d : Fin (m+1) →₀ ℕ) (hd : coeff d (pairTerm p I) ≠ 0)
    (h2 : subsetDegree S d = p-1)
    (h4 : subsetDegree (insert a (insert b S)) d = 6*p) :
    (X b-X a)^(p+1) ∣ pairTerm p I := by
  have hn : a ≠ b := ne_of_lt hab
  let U := insert a (insert b S)
  have hu : U.card = 4 := by simp [U,ha,hb,hn,hs]
  have hl := term_bound p I d hd S (by omega)
  have hr := term_bound p I d hd U (by omega)
  rw [hs, h2, show Nat.choose 2 2 = 1 by decide] at hl
  rw [hu, h4, show Nat.choose 4 2 = 6 by decide] at hr
  have hc : (S ∩ I).card = 1 := by
    have hj := Finset.card_le_card (show S ∩ I ⊆ S from Finset.inter_subset_left)
    rw [hs] at hj
    generalize (S ∩ I).card = j at *
    interval_cases j <;> norm_num [cost, Nat.choose] at *
  have hd' : (U ∩ I).card = 1 := by
    have hj := Finset.card_le_card (show U ∩ I ⊆ U from Finset.inter_subset_left)
    rw [hu] at hj
    generalize (U ∩ I).card = j at *
    interval_cases j <;> norm_num [cost, Nat.choose] at * <;> omega
  have he : S ∩ I = U ∩ I := Finset.eq_of_subset_of_card_le
    (Finset.inter_subset_inter_right (show S ⊆ U from fun i hi =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi))) (by omega)
  apply same_group_dvd p hp I _ _ hab
  · intro h
    exact ha (Finset.mem_inter.mp (he.symm ▸ (show a ∈ U ∩ I by simp [U,h]))).1
  · intro h
    exact hb (Finset.mem_inter.mp (he.symm ▸ (show b ∈ U ∩ I by simp [U,h]))).1

end FQHEResearch.PairedH01
