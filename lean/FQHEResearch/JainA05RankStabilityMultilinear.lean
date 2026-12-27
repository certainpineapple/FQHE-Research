import FQHEResearch.JainA05RankStabilityExpanded

/-! Paper I, §11. Row multilinearity and alternating signs of
the ordered determinant for an unrestricted polynomial input. -/

open Equiv Function
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainA05RowSweep JainA02OperatorDeterminant JainA02RelativeIdeal

variable {r m : ℕ}

noncomputable def detRows (H : P r) : MultilinearMap ℂ (fun _ : Fin (r+1) => Row) (P r) :=
  ∑ σ : Perm (Fin (r+1)), parity σ • (sweepRows H).domDomCongr σ

theorem detRows_apply (H : P r) (R : Fin (r+1) → Row) : detRows H R = detOn R H := by
  rw [detRows, MultilinearMap.sum_apply, detOn_sum]
  rfl

theorem detOn_perm (H : P r) (R : Fin (r+1) → Row) (σ : Perm (Fin (r+1))) :
    detOn (R ∘ σ) H = parity σ • detOn R H := by
  rw [detOn_sum, detOn_sum, Finset.smul_sum]
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Equiv.coe_mulLeft, parity_mul, smul_smul, ← mul_assoc]
  have hs : parity σ * parity σ = 1 := by
    rw [parity, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [hs,one_mul]
  rfl

theorem detOn_duplicate (H : P r) (R : Fin (r+1) → Row) (i j : Fin (r+1)) (hne : i ≠ j)
    (he : R i = R j) : detOn R H = 0 :=
  duplicate_rows_zero _ _ _ i j hne (by rw [he])

theorem detOn_update_sum {I : Type*} [Fintype I] (H : P r) (R : Fin (r+1) → Row)
    (j : Fin (r+1)) (B : I → Row) (c : I → ℂ) :
    detOn (update R j (∑ i, c i • B i)) H =
      ∑ i, c i • detOn (update R j (B i)) H := by
  simp only [← detRows_apply, MultilinearMap.map_update_sum, MultilinearMap.map_update_smul]

/-- The exterior coordinates of a determinant of s selected rows,
extended by zero to the other exterior degrees. -/
noncomputable def wedgeDet (R : Fin m → Row) (H : P r) (T : Finset (Fin m)) : P r :=
  if h : T.card = r+1 then detOn (R ∘ T.orderEmbOfFin h) H else 0

theorem wedgeDet_apply (R : Fin m → Row) (H : P r) (S : BlockRows m (r+1)) :
    wedgeDet R H S.val = detOn (R ∘ inside S) H := by
  rw [wedgeDet,dif_pos S.property]
  rfl

end FQHEResearch.JainA05RankStability.Exterior
