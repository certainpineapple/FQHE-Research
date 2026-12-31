import FQHEResearch.StaticD04SlotOrthoSum
import FQHEResearch.StaticD04CoordinateCreation

/-! Individual squared norms in the pure-power binomial decomposition.
The transverse direction need not be normalized. -/
namespace FQHEResearch.StaticD04
open StaticD03.Plane MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

private def coordAxis (j : Fin s) : Axis s := fun i => if i=j then 1 else 0

private theorem coord_axis_linear (j : Fin s) : linear (coordAxis j) = X j := by
  simp [linear,coordAxis,apply_ite,ite_mul]

private theorem coord_axis_unit (j : Fin s) : dot (coordAxis j) (coordAxis j) = 1 := by
  simp [dot,coordAxis,ite_mul]

private theorem coord_axis_transverse {j : Fin s} {w : Axis s} (hw : w j = 0) (r : ℕ) :
    lower (coordAxis j) (linear w^r) = 0 := by
  rw [lower_pow,lower_linear]
  simp [dot,coordAxis,ite_mul,hw]

def slotBinomialTerm (j : Fin s) (a : ℝ) (w : Axis s) (n k : ℕ) : P s :=
  C ((a:ℂ)^k * (n.choose k:ℂ)) * (X j^k * linear w^(n-k))

theorem slot_binomial_term_norm_sq {j : Fin s} (a : ℝ) {w : Axis s}
    (hw : w j = 0) {n k : ℕ} (hk : k ≤ n) :
    ‖slotBinomialTerm j a w n k‖^2 =
      (n.factorial:ℝ)*(n.choose k:ℝ)*(a^2)^k*(dot w w)^(n-k) := by
  have hh := occupied_norm (coord_axis_unit j) k (coord_axis_transverse hw (n-k))
  rw [coord_axis_linear,pure_power_norm_sq] at hh
  have ha : (|a|^k)^2 = (a^2)^k := by
    rw [← pow_mul,Nat.mul_comm k 2,pow_mul,sq_abs]
  have hc : (n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ) = (n.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  unfold slotBinomialTerm
  rw [C_mul',norm_smul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_natCast,mul_pow,mul_pow,ha,hh]
  calc
    _ = ((n.choose k:ℝ)*(k.factorial:ℝ)*((n-k).factorial:ℝ)) *
      ((n.choose k:ℝ)*(a^2)^k*(dot w w)^(n-k)) := by ring
    _ = _ := by rw [hc]; ring

end
end FQHEResearch.StaticD04
