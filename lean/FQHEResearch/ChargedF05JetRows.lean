import FQHEResearch.ChargedF05ReadTwo
import FQHEResearch.ChargedF05BridgeSweep

/-! The second pair contraction and the surviving row types. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows JainA05RowSweep JainA05PairJet JainA05PairSweep JainA05PairSum

variable {n p : ℕ}

theorem jet_rows (u v : ℂ) (hp : 1 ≤ p) (r : Fin (n+5) → Row) :
    twoRead p u v (localDet p r) =
      (chargedPowerPairScalar p 1)^2 •
        ∑ σ : Perm (Fin (n+5)), (JainA05PairSum.weight p u r σ *
          left p v (tail (r ∘ σ) 0) * right v (tail (r ∘ σ) 1)) •
          sweepRows (twoInput p u v) (tail (tail (r ∘ σ))) := by
  let a := shift (n:=n) 0
  let b := shift (n:=n) 1
  have ha (σ : Perm (Fin (n+5))) :
      JainA05PairSum.weight p u r (σ * swap a b) = -JainA05PairSum.weight p u r σ := by
    rw [JainA05PairSum.weight,JainA05PairSum.weight,signC_swap _ ((shift_inj (n:=n)).ne (by simp))]
    have hn (i : Fin (n+3)) : (1 : Fin (n+5)) ≠ shift i := by
      intro h
      exact Fin.succ_ne_zero i (Fin.succ_inj.mp h.symm)
    simp only [Perm.mul_apply,swap_apply_of_ne_of_ne (show 0 ≠ a from (Fin.succ_ne_zero _).symm)
      (show 0 ≠ b from (Fin.succ_ne_zero _).symm),swap_apply_of_ne_of_ne (show 1 ≠ a from hn 0) (show 1 ≠ b from hn 1),neg_mul]
  have hr (σ : Perm (Fin (n+5))) :
      tail (r ∘ (σ * swap a b : Perm (Fin (n+5)))) = tail (r ∘ σ) ∘ swap 0 1 := by
    funext i
    exact congrArg (r ∘ σ) (shift_swap i)
  rw [twoRead,LinearMap.comp_apply,oneRead,oneRead,first_pair hp,map_smul,prep]
  rw [contract hp v _ (Equiv.mulRight (swap a b)) (JainA05PairSum.weight p u r)
    (fun σ => tail (r ∘ σ)) ha hr,smul_smul,← pow_two,spec_two]


def pure (p : ℕ) (r : Fin (n+1) → Row) := ∀ i, r i = D p (r i).2

theorem pure_sweep (p : ℕ) (H : V (n+1)) (r : Fin (n+1) → Row)
    (a : ℂ) (h : a ≠ 0 → pure p r) :
    a • sweepRows H r = bridge p 1 0 H (a • (∏ i, chargedLiftRow i (r i).2)) := by
  rw [map_smul]
  by_cases ha : a = 0
  · simp [ha]
  · have hr : D p ∘ (fun i => (r i).2) = r := funext fun i => (h ha i).symm
    rw [← sweep_bridge,hr]

end FQHEResearch.OrbitalWindow.Mark
