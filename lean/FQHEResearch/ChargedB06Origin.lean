import FQHEResearch.ChargedB06Dressing
import FQHEResearch.ChargedB06Sample

/-! Uncentered subset minima on the dressed polynomial. Only the
forward implication is used here, so no translation assumption is
needed for the statement about relative ideals. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02OffsetScaling JainA02RelativeOrderExact
open JainA02HighestWeightDegree

variable {n p f D : ℕ}

theorem origin_of_relative (S : Finset (Fin (n+1))) (o : Fin (n+1)) (ho : o ∈ S)
    {c : ℕ} {v : P n} (hv : v ∈ relativeIdeal o S c) :
    orderAtLeast S c v := by
  rw [order_iff_scale_dvd]
  unfold relativeIdeal at hv
  induction hv using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    have hh (i : Fin c) : offsetScale S (diff o (w i).val) =
        Polynomial.C (diff o (w i).val) * Polynomial.X := by
      simp [offsetScale, diff, ho, (w i).property, sub_mul]
    unfold relativeGenerator
    rw [map_prod]
    simp only [hh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact dvd_mul_left _ _
  | zero => rw [map_zero]; exact dvd_zero _
  | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
  | smul r _ _ h => rw [smul_eq_mul,map_mul]; exact dvd_mul_of_dvd_right h _

theorem Leading.prefix {v : P n} (hv : Leading f D v) (r : ℕ)
    {a : Fin (n+1) → ℤ} (ha : sample (dress n (r+1) v) a ≠ 0)
    {k : ℕ} (e : Fin k ↪ Fin (n+1)) (hk : 0 < k) :
    (↑(r*k.choose 2 + lower k) : ℤ) ≤ ∑ i : Fin k, a (e i) := by
  let S := Finset.univ.map e
  have he : S.card = k := by simp [S]
  have h0 : e ⟨0,hk⟩ ∈ S := Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have ho := origin_of_relative S _ h0 (hv.dressed_order (r+1) S _ h0)
  have hn := sample_nonneg ha
  rw [sample,if_pos hn] at ha
  have hh := ho _ ha
  rw [he, Nat.add_sub_cancel, subsetDegree, Finset.sum_map] at hh
  have hu := Int.ofNat_le.mpr hh
  rw [Nat.cast_sum] at hu
  apply hu.trans
  exact Finset.sum_le_sum fun i _ => by
    change ((a (e i)).toNat:ℤ) ≤ a (e i)
    rw [Int.toNat_of_nonneg (hn _)]

end FQHEResearch.ChargedB06
