import FQHEResearch.ChargedF05Bridge

/-! Two forms of the physical sweep. Passing every row through the
common center polynomial cancels the derivative of its diagonal factor. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows JainA05RowSweep JainA02OperatorDeterminant

variable {n p : ℕ}

def tensor (n : ℕ) : MultilinearMap ℂ (fun _ : Fin (n+1) => Uni) (V (n+1)) :=
  (MultilinearMap.mkPiAlgebra ℂ (Fin (n+1)) (V (n+1))).compLinearMap (fun i => lift i)

theorem tensor_X (d : Fin (n+1) → ℕ) :
    tensor n (fun i => Polynomial.X^d i) = ∏ i, X i ^ d i := by
  change (∏ i, chargedLiftRow i (Polynomial.X^d i)) = _
  simp [chargedLiftRow,Polynomial.eval₂_pow]

theorem sweep_bridge (p : ℕ) (H : V (n+1)) (g : Fin (n+1) → Uni) :
    sweepRows H (D p ∘ g) = bridge p 1 0 H (∏ i, chargedLiftRow i (g i)) := by
  refine on_powers ((sweepRows H).compLinearMap (fun _ => derivativeRow p))
    ((bridge p 1 0 H).compMultilinearMap (tensor n)) ?_ g
  intro a r
  let f (i : Fin (n+1)) : Uni := Polynomial.X^(r i).val
  change sweepRows H (D p ∘ f) = bridge p 1 0 H (tensor n f)
  rw [show tensor n f = _ from tensor_X (fun i => (r i).val),bridge_basis,sweepRows_apply]
  induction List.finRange (n+1) with
  | nil => rfl
  | cons i l ih =>
    rw [sweep,ih,chargedPowerClearedRowsApply,localRow_apply]
    simp [chargedPowerClearedRow,chargedBasisF,chargedBasisG,chargedPhysicalRowB,f,D,
      chargedRowAt,chargedLiftRow,Polynomial.eval₂_mul]
    <;> ring

theorem sweep_cross {a : ℕ} (H : V (n+1)) (W : Uni) (p : ℕ)
    (r : Fin (n+1) → Fin a) :
    sweepRows H (fun i => D p (W * Polynomial.X^(r i).val)) =
      chargedPowerWRowsApply 1 (c p) W (fun i => (1,r i)) (List.finRange (n+1)) H := by
  rw [sweepRows_apply]
  induction List.finRange (n+1) with
  | nil => rfl
  | cons i l ih =>
    rw [sweep,ih,chargedPowerWRowsApply,localRow_apply]
    simp [chargedPowerRowFG,chargedBasisF,chargedBasisG,chargedPowerRowA,chargedPhysicalRowB,D]

theorem bridge_cross (hp : 1 ≤ p) (W : Uni) (H L : V (n+1)) :
    bridge p 1 0 (chargedPowerWCross p W*H) ((∏ i, chargedLiftRow i W)*L) =
      chargedPowerWCross p W *
        bridge p W (Polynomial.C (beta p)*W.derivative) H L := by
  induction L using MvPolynomial.induction_on' with
  | add F G h e => rw [mul_add,map_add,h,e,map_add,mul_add]
  | monomial d z =>
    let a := Finset.univ.sup (fun i => d i) + 1
    let r (i : Fin (n+1)) : Fin a :=
      ⟨d i,Nat.lt_succ_of_le (Finset.le_sup (f:=d) (Finset.mem_univ i))⟩
    let g (i : Fin (n+1)) := W * Polynomial.X^(r i).val
    have hg : (∏ i, chargedLiftRow i W) * (∏ i, X i ^ d i) =
        ∏ i, chargedLiftRow i (g i) := by
      simp [g,r,chargedLiftRow,Polynomial.eval₂_mul,Polynomial.eval₂_pow,Finset.prod_mul_distrib]
    rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),mul_left_comm _ (C z),
      ← smul_eq_C_mul,← smul_eq_C_mul,map_smul,map_smul,mul_smul_comm,hg,← sweep_bridge]
    congr 1
    change sweepRows _ (fun i => D p (W * Polynomial.X^(r i).val)) =
      _ * bridge _ _ _ _ (∏ i, X i ^ (r i).val)
    rw [sweep_cross,chargedPowerWRowsApply_cross _ hp,bridge_basis]
    rfl

end FQHEResearch.OrbitalWindow.Mark
