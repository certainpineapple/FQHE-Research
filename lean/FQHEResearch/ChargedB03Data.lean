import FQHEResearch.ChargedB03Readout
import FQHEResearch.ChargedB03Regular
import FQHEResearch.ChargedB03Clear

/-! B.24 in normalized coordinates, including the case in which
the common diagonal value vanishes. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02CompactEq14 JainA02Eq15Product

variable {k s h : ℕ} {T : RPoly k s} {a : Fin s → Fin k} {i j : Fin k} {γ : ℝ}

noncomputable def data (T : RPoly k s) (a : Fin s → Fin k) : Centers k :=
  cancelFactor (denom a) (place a T)

structure Balanced (h : ℕ) (γ : ℝ) (T : RPoly k s) : Prop extends Layer h T where
  large : 1 < γ
  exchange : Exchange γ T

variable (B : Balanced h γ T)
include B

theorem Balanced.factor (ha : ∀ r, occ a r ≤ 2) : place a T = denom a * data T a := by
  obtain ⟨D,hD⟩ := B.exchange.clear B.large B.toLayer a ha
  rw [data,hD,cancel_mul _ (denom_ne _)]

theorem Balanced.degree (ha : ∀ r, occ a r ≤ 2) (hn : data T a ≠ 0) (i : Fin k) :
    degreeOf i (data T a) + occ a i * h ≤ 1 + occ a i :=
  B.toLayer.budget (B.factor ha) hn i

theorem Balanced.diagonal {t : Fin s} (ha : ∀ r, occ a r ≤ 2)
    (ht : a t = i) (hi : occ a i = 2) (hj : occ a j = 0) :
    rename (collapseAny j i) (data T a) =
      C (γ : ℂ) * rename (collapseAny j i) (data T (Function.update a t j)) := by
  have hij : i ≠ j := by rintro rfl; omega
  let b := Function.update a t j
  obtain ⟨hb₁,hb₂⟩ := occ_transfer ht hij
  have hbi : occ b i = 1 := by unfold b; omega
  have hbj : occ b j = 1 := by unfold b; omega
  have hb (r) : occ b r ≤ 2 := by
    have hu := occ_move a t j r
    by_cases h : j = r
    · subst r; omega
    rw [if_neg h] at hu
    unfold b
    have := ha r
    omega
  have hd := B.exchange a t j (by rw [ht]; exact hij) (by rw [ht,hi])
  rw [ht,B.factor ha,B.factor hb,denom_rest hij a,denom_rest hij b,hi,hj,hbi,hbj] at hd
  let F := rest i j a * data T a - C (γ:ℂ) * (rest i j b * data T b)
  have hz : X i-X j ∣ F := by
    obtain ⟨Q,hQ⟩ := hd
    refine ⟨Q,mul_left_cancel₀ (pow_ne_zero 2 (generic_diff_prime j i hij.symm).ne_zero) ?_⟩
    change (X i-X j)^2 * F = (X i-X j)^2 * ((X i-X j)*Q)
    rw [← mul_assoc,← pow_succ,← hQ]
    unfold F b
    ring
  have he : rename (collapseAny j i) F = 0 := by
    obtain ⟨Q,hQ⟩ := hz
    simp [hQ,collapseAny,hij.symm]
  unfold F b at he
  rw [map_sub,map_mul,map_mul,map_mul,rename_C,rest_move ht,
    mul_left_comm (C (γ:ℂ)),← mul_sub] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (rest_ne _ _ _))

end FQHEResearch.SingleHole
