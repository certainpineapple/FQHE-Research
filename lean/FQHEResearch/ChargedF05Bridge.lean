import FQHEResearch.ChargedF05Parameters
import FQHEResearch.ChargedB01PowerDoubleCopyComponent
import FQHEResearch.JainA05RowSweep

/-! The two-copy bridge on pure derivative rows. Multilinearity
extends the B01 monomial identity to unbounded polynomial symbols. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows JainA05RowSweep JainA02OperatorDeterminant

variable {n : ℕ}

def bridge (p : ℕ) (W N : Uni) (H : V (n+1)) :=
  chargedPowerComponentBridgeLinear 1 (c p) W N 1 H

theorem bridge_basis {a : ℕ} (p : ℕ) (W N : Uni) (H : V (n+1))
    (r : Fin (n+1) → Fin a) :
    bridge p W N H (∏ i : Fin (n+1), X i ^ (r i).val) =
    chargedPowerClearedRowsApply 1 (c p) W N (fun i => (1,r i)) (List.finRange (n+1)) H := by
  have h := chargedPowerComponentBridge_monomial 1 (c p) W N (fun i => (1,r i)) 1 H
  change bridge p W N H (monomial (chargedExponentVector (fun i => (r i).val)) 1) = _ at h
  simpa only [← chargedExponentMonomial,map_one,one_mul] using h

def derivativeRow (p : ℕ) : Uni →ₗ[ℂ] Row where
  toFun := D p
  map_add' f g := by simp [D,mul_add,Prod.mk_add_mk]
  map_smul' a f := by
    simp [D,Prod.smul_mk,Polynomial.smul_eq_C_mul]
    ring

def lift (i : Fin (n+1)) : Uni →ₗ[ℂ] V (n+1) where
  toFun := chargedLiftRow i
  map_add' f g := by simp [chargedLiftRow,Polynomial.eval₂_add]
  map_smul' a f := by rw [RingHom.id_apply,smul_eq_C_mul,lift_smul]

theorem on_powers (L R : MultilinearMap ℂ (fun _ : Fin (n+1) => Uni) (V (n+1)))
    (h : ∀ (a : ℕ) (r : Fin (n+1) → Fin a),
      L (fun i => Polynomial.X^(r i).val) = R (fun i => Polynomial.X^(r i).val))
    (g : Fin (n+1) → Uni) : L g = R g := by
  have he : g = fun i => ∑ m ∈ (g i).support,
      (g i).coeff m • (Polynomial.X^m : Uni) := by
    funext i
    simp only [Polynomial.smul_eq_C_mul]
    exact (g i).as_sum_support_C_mul_X_pow
  let s (i : Fin (n+1)) := (g i).support
  let f (i : Fin (n+1)) (m : ℕ) := (g i).coeff m • (Polynomial.X^m : Uni)
  rw [he,L.map_sum_finset (α:=fun _ => ℕ) f s,R.map_sum_finset (α:=fun _ => ℕ) f s]
  apply Finset.sum_congr rfl
  intro b _
  let a := Finset.univ.sup b + 1
  let r (i : Fin (n+1)) : Fin a :=
    ⟨b i,Nat.lt_succ_of_le (Finset.le_sup (f:=b) (Finset.mem_univ i))⟩
  have hL := L.map_smul_univ (fun i => (g i).coeff (b i)) (fun i => Polynomial.X^(b i))
  have hR := R.map_smul_univ (fun i => (g i).coeff (b i)) (fun i => Polynomial.X^(b i))
  exact hL.trans ((congrArg (fun x => (∏ i, (g i).coeff (b i)) • x) (h a r)).trans hR.symm)

end FQHEResearch.OrbitalWindow.Mark
