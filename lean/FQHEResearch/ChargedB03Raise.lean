import FQHEResearch.ChargedB03Blocks

/-! Full initial segments of both lists are annihilated by
the raising operator. In the auxiliary construction this takes
place modulo the ordinary two-level image. -/

namespace FQHEResearch.SingleHole
open Function Exciton JainA02RelativeIdeal JainA05LocalRows JainA05LocalOrders
open JainA02GlobalRaise JainA05RankStability.Exterior

variable {k q p m : ℕ}

theorem Closed.zero {T : Fin k → Row} (hT : Closed T)
    (F : (Fin k → Row) → P q)
    (hF : ∀ i (c : ℂ) r, F (update T i (c • r)) = (c:ℂ) • F (update T i r))
    (hd : ∀ (R : Fin k → Row) i j, i ≠ j → R i = R j → F R = 0) :
    ∑ i, F (update T i (rowDeriv (T i))) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rcases hT i with h|⟨j,hij,c,h⟩
  · rw [h]; simpa only [zero_smul] using hF i 0 0
  rw [h,hF,hd _ i j hij (by simp [hij.symm]),smul_zero]

theorem Closed.raise {T : Fin (q+1) → Row} (hT : Closed T) (p : ℕ) :
    globalRaise (localDet p T) = 0 := by
  rw [raise_det]
  exact hT.zero (localDet p) (localDet_smul p T)
    (fun R i j h he => detOn_duplicate ((chargedVandermonde : P q)^p) R i j h he)

theorem Closed.theta {T : Fin q → Row} (hT : Closed T)
    (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (ht : ∀ i, InK (p*q) m (T i)) :
    globalRaise (Exciton.theta p m T) ∈ ordinary p m q := by
  have h := raise_theta_mod hp hm T ht
  rw [hT.zero (Exciton.theta p m) (theta_smul p m T)
    (fun R _ _ => theta_duplicate p m R),sub_zero] at h
  exact h

variable {l u : ℕ} (d : Fin (q+1) ≃ Fin l ⊕ Fin u)

theorem block_low (D : ℕ) (hl : l ≤ m+1) (hu : u ≤ m+3) (i : Fin (q+1)) :
    block d (slope D m) i ∈ chargedOriginalRowSpace m (D:ℂ) := by
  unfold block
  cases d i with
  | inl j => exact e_low D (by omega : j.val ≤ m)
  | inr j => exact upper_low D (by omega : j.val ≤ m+2)

theorem block_ne (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hl : l ≤ m+1) (hu : u ≤ m+3) :
    localDet p (block d (slope (p*q) m)) ≠ 0 := by
  obtain ⟨L,hL⟩ := read_minor hp hm (coordinate d (slope (p*q) m))
  have he := hL _ (block_low d (p*q) hl hu)
  rw [block_minor,Matrix.det_one] at he
  intro hz
  rw [hz,map_zero] at he
  exact zero_ne_one he

end FQHEResearch.SingleHole
