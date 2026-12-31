import FQHEResearch.ChargedF05BBlock
import FQHEResearch.ChargedF05Strip

/-! Specializing alternating B blocks at one or two centers. -/

open MvPolynomial Matrix
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n : ℕ}

theorem pin_lift_zero (w : ℂ) (F : Uni) :
    pin (n+1) w (chargedLiftRow 0 F) = C (F.eval w) := by
  induction F using Polynomial.induction_on' with
  | add F G h e => rw [chargedLiftRow_add,map_add,h,e,Polynomial.eval_add,map_add]
  | monomial d a =>
    simp only [pin,chargedLiftRow,Polynomial.eval₂_monomial,map_mul,map_pow,
      chargedResidueHeadSpecialize_X_zero,chargedResidueHeadSpecialize_C,Polynomial.eval_monomial]

theorem pin_lift_succ (i : Fin (n+1)) (w : ℂ) (F : Uni) :
    pin (n+1) w (chargedLiftRow i.succ F) = chargedLiftRow i F := by
  induction F using Polynomial.induction_on' with
  | add F G h e => rw [chargedLiftRow_add,map_add,h,e,chargedLiftRow_add]
  | monomial d a =>
    simp only [pin,chargedLiftRow,Polynomial.eval₂_monomial,map_mul,map_pow,
      chargedResidueHeadSpecialize_X_succ,chargedResidueHeadSpecialize_C]

theorem one_block (w : ℂ) (g : Fin (n+2) → Uni) :
    pin (n+1) w (BBlock g) = (matrixOne w g).det := by
  rw [BBlock,RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i l
  cases l using Fin.cases with
  | zero => exact pin_lift_zero _ _
  | succ l => exact pin_lift_succ l _ _

theorem two_block (u v : ℂ) (g : Fin (n+3) → Uni) :
    pin (n+1) v (pin (n+2) u (BBlock g)) = (matrixTwo u v g).det := by
  rw [one_block,RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i l
  cases l using Fin.cases with
  | zero => exact chargedResidueHeadSpecialize_C ..
  | succ l =>
    cases l using Fin.cases with
    | zero => exact pin_lift_zero _ _
    | succ l => exact pin_lift_succ l _ _

theorem pin_pinned (u v : ℂ) :
    pin n v (pinned (n+1) u) = C (v-u) * pinned n u := by
  rw [pinned,Fin.prod_univ_succ]
  simp only [pinned,pin,map_mul,map_prod,map_sub,chargedResidueHeadSpecialize_X_zero,
    chargedResidueHeadSpecialize_X_succ,chargedResidueHeadSpecialize_C]

theorem two_delta (u v : ℂ) :
    pin (n+1) v (pin (n+2) u chargedVandermonde) =
      C (v-u) * (pinned (n+1) u * pinned (n+1) v * chargedVandermonde) := by
  rw [pin,chargedResidueHeadSpecialize_delta,map_mul,chargedResidueHeadSpecialize_delta]
  change pin (n+1) v (pinned (n+2) u) * _ = _
  rw [pin_pinned,pinned,pinned]
  ring

end FQHEResearch.OrbitalWindow.Mark
