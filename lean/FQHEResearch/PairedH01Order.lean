import FQHEResearch.PairedH01Group
import FQHEResearch.JainA08OriginOrder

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

variable {m : ℕ}

theorem squareDelta_subset {I J : Finset (Fin (m+1))} (h : I ⊆ J) :
    squareDelta I ∣ squareDelta J := by
  unfold squareDelta
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset I J _ h)
  apply Finset.prod_dvd_prod_of_dvd
  intro i _
  exact Finset.prod_dvd_prod_of_subset I J _ h

theorem squareDelta_scale (S I : Finset (Fin (m+1))) (o : Fin (m+1)) (h : I ⊆ S) :
    (Polynomial.X : Polynomial (P m)) ^ (2*I.card.choose 2) ∣
      offsetScale (S.erase o) (centerMap S o (squareDelta I)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    obtain ⟨has, his⟩ := Finset.insert_subset_iff.mp h
    rw [squareDelta_insert I a ha, map_mul, map_mul, Finset.card_insert_of_not_mem ha,
      Nat.choose, Nat.choose_one_right, Nat.mul_add, pow_add]
    apply mul_dvd_mul _ (ih his)
    rw [map_prod, map_prod]
    have he : (Polynomial.X : Polynomial (P m))^(2*I.card) =
        ∏ _i ∈ I, (Polynomial.X : Polynomial (P m))^2 := by
      rw [Finset.prod_const, pow_mul]
    rw [he]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    rw [map_pow, map_pow]
    apply pow_dvd_pow_of_dvd
    rw [map_sub, map_sub, centered_scaled_X, centered_scaled_X]
    simp only [collapseCluster, if_pos has, if_pos (his hi), add_sub_add_left_eq_sub, ← mul_sub]
    exact dvd_mul_right _ _

theorem squareDelta_order (S I : Finset (Fin (m+1))) (o : Fin (m+1)) (d : ℕ) :
    squareDelta I ^ d ∈ relativeIdeal o S (d * (2*(S ∩ I).card.choose 2)) := by
  rw [relative_order_iff, order_iff_scale_dvd, map_pow, map_pow, Nat.mul_comm, pow_mul]
  apply pow_dvd_pow_of_dvd
  exact dvd_trans (squareDelta_scale S (S ∩ I) o Finset.inter_subset_left)
    (map_dvd _ (map_dvd _ (squareDelta_subset Finset.inter_subset_right)))

noncomputable def pairTerm (p : ℕ) (I : Finset (Fin (m+1))) : P m :=
  Delta m^(p-1) * (squareDelta I^3 * squareDelta Iᶜ)

/-- Internal relative degree, before the common statistics power. -/
def cost (l j : ℕ) := 6*j.choose 2 + 2*(l-j).choose 2

theorem term_order (p : ℕ) (S I : Finset (Fin (m+1))) (o : Fin (m+1)) (ho : o ∈ S) :
    pairTerm p I ∈ relativeIdeal o S
      ((p-1)*S.card.choose 2 + cost S.card (S ∩ I).card) := by
  have hc : (S ∩ Iᶜ).card = S.card - (S ∩ I).card := by
    rw [← Finset.sdiff_eq_inter_compl]
    have h := Finset.card_inter_add_card_sdiff S I
    omega
  have h := relative_mul S o _ _ _ _ (squareDelta_order S I o 3) (squareDelta_order S Iᶜ o 1)
  rw [hc, one_mul, pow_one, ← Nat.mul_assoc] at h
  exact relative_mul S o _ _ _ _ (Delta_pow_relative_order S o ho (p-1)) h

theorem cost_small (l j : ℕ) (hl : 2 ≤ l) (hu : l ≤ 5) (hj : j ≤ l) :
    (JainA02NativeClusterOrder.physicalCut 1 l) ≤ cost l j := by
  interval_cases l <;> interval_cases j <;> decide

end FQHEResearch.PairedH01
