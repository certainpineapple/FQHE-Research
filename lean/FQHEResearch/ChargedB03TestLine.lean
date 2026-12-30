import FQHEResearch.ChargedB03Pin
import FQHEResearch.ChargedB03Interpolation
import Mathlib.Algebra.MvPolynomial.Funext

/-! Polynomial continuation of a line test proved off a proper
exceptional locus. At each stage a single linear factor is removed. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02CompactEq14

variable {I : Type} [DecidableEq I] {i j : I}

def moving (j : I) (r : I) : ℂ := if r = j then 1 else 0

theorem along_gap (hij : i ≠ j) (z : I → ℂ) (he : z i = z j) :
    line z (moving j) (X j-X i) = Polynomial.X := by
  simp [line,moving,hij,he] <;> ring

theorem test_line {P M : MvPolynomial I ℂ} (hij : i ≠ j)
    (hm : rename (collapseAny i j) M ≠ 0) {d : ℕ}
    (ht : ∀ z : I → ℂ, z i = z j → eval z M ≠ 0 →
      Polynomial.X ^ d ∣ line z (moving j) P) :
    (X j-X i)^d ∣ P := by
  induction d generalizing P with
  | zero => simp
  | succ d ih =>
    have hz : rename (collapseAny i j) P = 0 := by
      apply (mul_eq_zero.mp (show rename (collapseAny i j) M * rename (collapseAny i j) P = 0
        from ?_)).resolve_left hm
      apply MvPolynomial.funext
      intro z
      rw [map_mul,map_zero,eval_rename,eval_rename]
      by_cases hn : eval (z ∘ collapseAny i j) M = 0
      · exact mul_eq_zero_of_left hn _
      have hc := Polynomial.X_pow_dvd_iff.mp (ht _ (by simp [collapseAny,hij]) hn) 0
        (Nat.succ_pos _)
      rw [line_zero] at hc
      exact mul_eq_zero_of_right _ hc
    obtain ⟨Q,hQ⟩ := diagonal_dvd hz
    rw [hQ,pow_succ']
    apply mul_dvd_mul (dvd_refl _)
    apply ih
    intro z he hn
    have hd := ht z he hn
    rw [hQ,map_mul,along_gap hij z he,pow_succ'] at hd
    exact (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hd

theorem eval_line_zero (z u : I → ℂ) (F : MvPolynomial I ℂ) :
    Polynomial.eval 0 (line z u F) = eval z F := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,line_zero]

theorem line_X (z u : I → ℂ) (r : I) :
    line z u (X r) = Polynomial.C (z r) + Polynomial.C (u r) * Polynomial.X := by
  simp [line]

end FQHEResearch.SingleHole
