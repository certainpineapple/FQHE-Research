import FQHEResearch.ChargedB04Projection

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

/-- The coefficients of 1, ∂ and ∂², in that order. -/
abbrev Row := ℂ[X] × ℂ[X] × ℂ[X]

inductive Axis where
  | up
  | down

noncomputable def orbit (a : Axis) (N : ℕ) (f : ℂ[X]) : ℂ[X] :=
  match a with
  | .up => f.derivative
  | .down => C (N:ℂ)*X*f-X^2*f.derivative

noncomputable def action (d : Row) (f : ℂ[X]) : ℂ[X] :=
  chargedQPRowAction d.1 d.2.1 d.2.2 f

/-- Infinitesimal action on an operator between fluxes P and P+m.
The principal coefficient C transforms as an ordinary polynomial
of spin (m+4)/2. The lower coefficients have triangular corrections. -/
noncomputable def rotate (a : Axis) (P m : ℕ) (d : Row) : Row :=
  match a with
  | .up => (d.1.derivative,d.2.1.derivative,d.2.2.derivative)
  | .down =>
    (orbit .down m d.1-C (P:ℂ)*d.2.1,
     orbit .down (m+2) d.2.1-C (2*((P:ℂ)-1))*d.2.2,
     orbit .down (m+4) d.2.2)

theorem rotate_top (a : Axis) (P m : ℕ) (d : Row) :
    (rotate a P m d).2.2 = orbit a (m+4) d.2.2 := by cases a <;> rfl

theorem action_comm (a : Axis) (P m : ℕ) (d : Row) (f : ℂ[X]) :
    orbit a (P+m) (action d f) =
      action (rotate a P m d) f + action d (orbit a P f) := by
  cases a <;>
    simp only [orbit,action,rotate,chargedQPRowAction,derivative_mul,map_add,map_sub,
      derivative_C,derivative_X,derivative_X_pow,Nat.cast_add,map_natCast,map_mul,map_ofNat,
      map_one,Nat.cast_ofNat,zero_mul,zero_add,mul_zero,add_zero,one_mul,mul_one] <;>
    norm_num <;> ring

theorem orbit_up_X (N j : ℕ) :
    orbit .up N (X^j) = C (j:ℂ)*X^(j-1) := by
  simp [orbit,derivative_X_pow]

theorem orbit_down_X (N j : ℕ) :
    orbit .down N (X^j) = C ((N:ℂ)-j)*X^(j+1) := by
  cases j with
  | zero => simp [orbit]
  | succ j =>
    rw [orbit,derivative_X_pow,Nat.succ_sub_one]
    simp only [pow_succ,map_sub,map_natCast]
    ring

theorem action_Cmul (d : Row) (c : ℂ) (f : ℂ[X]) :
    action d (C c*f)=C c*action d f := by
  simp only [action,chargedQPRowAction,derivative_mul,derivative_C,zero_mul,zero_add]
  ring

theorem action_sub (d e : Row) (f : ℂ[X]) :
    action (d-e) f=action d f-action e f := by
  simp only [action,chargedQPRowAction,Prod.fst_sub,Prod.snd_sub]
  ring

theorem action_smul (d : Row) (c : ℂ) (f : ℂ[X]) :
    action (c • d) f=C c*action d f := by
  simp only [action,chargedQPRowAction,Prod.smul_fst,Prod.smul_snd,smul_eq_C_mul]
  ring

theorem orbit_degree (a : Axis) {N : ℕ} (f : ℂ[X]) (hf : f.natDegree ≤ N) :
    (orbit a N f).natDegree ≤ N := by
  cases a with
  | up => exact le_trans (natDegree_derivative_le f) (by omega)
  | down =>
    apply (chargedQP_degree_iff_coeff N _).2
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [orbit,mul_assoc,coeff_sub,coeff_C_mul,coeff_X_mul]
      have hcoef : (X^2 * f.derivative).coeff (j+1) = f.coeff j * (j:ℂ) := by
        rw [pow_two,mul_assoc,coeff_X_mul]
        cases j with
        | zero => simp
        | succ j => simp [coeff_derivative]
      rw [hcoef]
      by_cases h : j=N
      · rw [h,mul_comm,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        ring

def Valid (P m : ℕ) (d : Row) : Prop :=
  ∀ k : ℕ, k≤P → (action d (X^k)).natDegree ≤ P+m

theorem Valid.sub {P m : ℕ} {d e : Row} (hd : Valid P m d) (he : Valid P m e) :
    Valid P m (d-e) := by
  intro k hk
  rw [action_sub]
  exact le_trans (natDegree_sub_le _ _) (max_le (hd k hk) (he k hk))

theorem Valid.smul {P m : ℕ} {d : Row} (hd : Valid P m d) (c : ℂ) :
    Valid P m (c • d) := by
  intro k hk
  rw [action_smul]
  exact le_trans (natDegree_C_mul_le _ _) (hd k hk)

theorem Valid.rotate {P m : ℕ} {d : Row} (hd : Valid P m d) (a : Axis) :
    Valid P m (SingleQP.rotate a P m d) := by
  intro k hk
  rw [eq_sub_of_add_eq (action_comm a P m d (X^k)).symm]
  refine le_trans (natDegree_sub_le _ _) (max_le (orbit_degree a _ (hd k hk)) ?_)
  cases a with
  | up =>
    rw [orbit_up_X,action_Cmul]
    exact le_trans (natDegree_C_mul_le _ _) (hd _ (by omega))
  | down =>
    rw [orbit_down_X,action_Cmul]
    by_cases h : k=P
    · simp [h]
    · exact le_trans (natDegree_C_mul_le _ _) (hd _ (by omega))

end FQHEResearch.SingleQP
