import FQHEResearch.ChargedCenterDivision
import FQHEResearch.ChargedWeightedPoles
import Mathlib.Algebra.Polynomial.Monic

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedB02CenterProduct_monic (S : Finset ℂ) :
    (chargedCenterProduct S).Monic := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chargedCenterProduct]
  | @insert w S hw ih =>
    rw [chargedCenterProduct_insert S w hw]
    exact (monic_X_sub_C w).mul ih

theorem chargedB02CenterProduct_top (S : Finset ℂ) :
    (chargedCenterProduct S).coeff S.card=1 := by
  rw [←chargedCenterProduct_natDegree,coeff_natDegree]
  exact chargedB02CenterProduct_monic S

theorem chargedB02PoleNumerator_degree (S : Finset ℂ) (weights : ℂ→ℝ) :
    (chargedPoleNumerator S weights).natDegree≤S.card-1 := by
  classical
  unfold chargedPoleNumerator
  apply natDegree_sum_le_of_forall_le
  intro w hw
  calc
    _ ≤ (C (weights w : ℂ)).natDegree+(chargedCenterProduct (S.erase w)).natDegree := natDegree_mul_le
    _ = S.card-1 := by simp [chargedCenterProduct_natDegree,Finset.card_erase_of_mem hw]

theorem chargedB02PoleNumerator_top (S : Finset ℂ) (weights : ℂ→ℝ) :
    (chargedPoleNumerator S weights).coeff (S.card-1)=∑ w∈S,(weights w : ℂ) := by
  classical
  simp only [chargedPoleNumerator,finset_sum_coeff,coeff_C_mul]
  apply Finset.sum_congr rfl
  intro w hw
  have hh : (S.erase w).card=S.card-1 := Finset.card_erase_of_mem hw
  rw [←hh,chargedB02CenterProduct_top,mul_one]

theorem chargedB02CenterProduct_derivative_eval (S : Finset ℂ) (w : ℂ) (hw : w∈S) :
    (chargedCenterProduct S).derivative.eval w=(chargedCenterProduct (S.erase w)).eval w := by
  classical
  have he : insert w (S.erase w)=S := Finset.insert_erase hw
  rw [←he,chargedCenterProduct_insert _ _ (Finset.not_mem_erase _ _),derivative_mul]
  simp

private theorem chargedB02_poly_zero_center_degree (S : Finset ℂ) (p : ℂ[X])
    (hdeg : p.natDegree<S.card) (hroots : ∀ w∈S,p.eval w=0) : p=0 := by
  by_contra hp
  obtain ⟨Q,_,_,he⟩ := chargedCenterProduct_division_degree S p hroots hp
  omega

/-- Original L119–125: the two low-shell covectors at every center
have trivial common kernel.  The sum of the derivative weights is
the exact obstruction; no generic invertibility assumption. -/
theorem chargedB02QP_low_two_shell_kernel (S : Finset ℂ) (hn : 0<S.card)
    (weights : ℂ→ℝ) (P : ℂ) (hP : (∑ w∈S,(weights w : ℂ))≠P)
    (A B : ℂ[X]) (hA : A.natDegree≤S.card-1) (hB : B.natDegree≤S.card)
    (hborder : A.coeff (S.card-1)= -P*B.coeff S.card)
    (hBroot : ∀ w∈S,B.eval w=0)
    (hAroot : ∀ w∈S,A.eval w+(weights w : ℂ)*B.derivative.eval w=0) :
    A=0 ∧ B=0 := by
  classical
  by_cases hb : B=0
  · refine ⟨?_,hb⟩
    apply chargedB02_poly_zero_center_degree S A (by omega)
    intro w hw
    simpa [hb] using hAroot w hw
  · obtain ⟨Q,hQ0,hQ,hdeg⟩ := chargedCenterProduct_division_degree S B hBroot hb
    have hqdeg : Q.natDegree=0 := by omega
    have hq : Q=C (Q.coeff 0) := by
      ext i
      cases i with
      | zero => simp
      | succ i =>
        have hi : Q.natDegree < i+1 := by omega
        simp [coeff_eq_zero_of_natDegree_lt hi]
    let β := Q.coeff 0
    have hBrep : B=C β*chargedCenterProduct S := by
      rw [hQ,hq]
      exact mul_comm _ _
    have hBtop : B.coeff S.card=β := by
      rw [hBrep,coeff_C_mul,chargedB02CenterProduct_top,mul_one]
    let N := chargedPoleNumerator S weights
    have hR : (A+C β*N).natDegree<S.card := by
      have hN : N.natDegree≤S.card-1 := chargedB02PoleNumerator_degree S weights
      have hmul : (C β*N).natDegree≤N.natDegree := by
        calc
          _ ≤ (C β).natDegree+N.natDegree := natDegree_mul_le
          _ = N.natDegree := by simp
      exact lt_of_le_of_lt ((natDegree_add_le _ _).trans (max_le hA (hmul.trans hN))) (by omega)
    have hzero : A+C β*N=0 := by
      apply chargedB02_poly_zero_center_degree S _ hR
      intro w hw
      have he := hAroot w hw
      rw [hBrep,derivative_C_mul,eval_mul,eval_C,chargedB02CenterProduct_derivative_eval S w hw] at he
      change (A+C β*chargedPoleNumerator S weights).eval w=0
      rw [eval_add,eval_mul,eval_C,chargedPoleNumerator_eval S weights w hw]
      calc
        _ = A.eval w+(weights w : ℂ)*(β*(chargedCenterProduct (S.erase w)).eval w) := by ring
        _ = 0 := he
    have hcoeff := congrArg (fun p : ℂ[X]=>p.coeff (S.card-1)) hzero
    simp only [coeff_add,coeff_C_mul,coeff_zero] at hcoeff
    have hNtop : N.coeff (S.card-1)=∑ w∈S,(weights w : ℂ) := chargedB02PoleNumerator_top S weights
    rw [hNtop,hborder,hBtop] at hcoeff
    have hmul : β*((∑ w∈S,(weights w : ℂ))-P)=0 := by
      calc
        _ = -P*β+β*(∑ w∈S,(weights w : ℂ)) := by ring
        _ = 0 := hcoeff
    have hβ : β=0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hP)
    exact False.elim (hb (by rw [hBrep,hβ,map_zero,zero_mul]))

/-- The literal original count of derivative weights for n≥3d≥3. -/
theorem chargedB02QP_weight_sum (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n) :
    ((2*d : ℕ) : ℝ)*(9/11)+((n-3*d : ℕ) : ℝ)*(1/2) =
      (n : ℝ)/2+3*(d : ℝ)/22 := by
  rw [Nat.cast_sub hn]
  push_cast
  ring

theorem chargedB02QP_weight_sum_lt (n d : ℕ) (hd : 1≤d) (hn : 3*d≤n) :
    ((2*d : ℕ) : ℝ)*(9/11)+((n-3*d : ℕ) : ℝ)*(1/2) < 4*(n : ℝ)-2 := by
  rw [chargedB02QP_weight_sum n d hd hn]
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hn' : (3:ℝ)*(d:ℝ)≤n := by exact_mod_cast hn
  linarith

end FQHEResearch
