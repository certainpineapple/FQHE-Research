import FQHEResearch.StaticD03Parity
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Data.Matrix.Notation

/-! A zero lift at every allowed pair exponent l. The coefficient of
the bar on particle 1 minus that on particle 0 is the pair difference.
Projection replaces each bar by its corresponding derivative. -/

namespace FQHEResearch.StaticD03.Plane
open MvPolynomial JainDifferencePrime
noncomputable section

def delta : P 2 := difference 0 1

def lift (l : ℕ) (s : Pattern 2) : P 2 :=
  (if s 1 then delta^(l+1) else 0) - (if s 0 then delta^(l+1) else 0)

def project (F : Wave 2) : P 2 :=
  F ![false,false] + pderiv 0 (F ![true,false]) + pderiv 1 (F ![false,true]) +
    pderiv 0 (pderiv 1 (F ![true,true]))

theorem delta_ne : delta ≠ 0 := (difference_prime _ _ (by decide : (0:Fin 2) ≠ 1)).ne_zero

theorem project_lift (l : ℕ) :
    project (lift l) = 2 * ((l : P 2) + 1) * delta^l := by
  have h₀ : pderiv 0 delta = -1 := by simp [delta, difference]
  have h₁ : pderiv 1 delta = 1 := by simp [delta, difference]
  simp [project, lift, pderiv_pow, h₀, h₁]
  ring

theorem project_lift_ne (l : ℕ) : project (lift l) ≠ 0 := by
  letI : NoZeroDivisors (P 2) := finiteMvPolynomial_noZeroDivisors ℂ 2
  rw [project_lift]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ delta_ne)
  · intro h
    have he := congrArg (MvPolynomial.eval (fun _ => (0:ℂ))) h
    rw [map_ofNat, map_zero] at he
    norm_num at he
  · have hm : ((l:ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
    intro h
    exact hm (by simpa using congrArg (MvPolynomial.eval (fun _ => (0:ℂ))) h)

theorem lift_factor (l : ℕ) (s : Pattern 2) (i j : Fin 2) (hne : i ≠ j) :
    difference i j ^ (l+1) ∣ lift l s := by
  have h : difference i j ^ (l+1) ∣ delta^(l+1) := by
    apply pow_dvd_pow_of_dvd
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact dvd_refl _
    · refine ⟨-1, ?_⟩
      unfold delta difference
      change X (1:Fin 2) - X 0 = (X 0 - X 1) * (-1 : P 2)
      ring
    · exact (hne rfl).elim
  unfold lift
  apply dvd_sub <;> split_ifs <;> first | exact h | exact dvd_zero _

theorem lift_zero (l : ℕ) : Zero l (lift l) := by
  intro i j hij s
  have h := lift_factor l s i j hij
  have h' := lift_factor l (s ∘ Equiv.swap i j) i j hij
  split_ifs
  · exact (vanish_iff i j hij _ _).mpr h
  · rw [vanish_iff i j hij, vanish_iff i j hij]
    exact ⟨dvd_add h h', dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (dvd_sub h h')⟩

theorem lift_statistics (l : ℕ) : Statistics l (lift l) := by
  have h : rename (Equiv.swap (0 : Fin 2) 1) delta = -delta :=
    JainDifferenceParity.difference_rename_swap _ _
  intro i j hij s
  have he : Equiv.swap i j = Equiv.swap (0 : Fin 2) 1 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rfl
    · exact Equiv.swap_comm _ _
    · exact (hij rfl).elim
  rw [he]
  simp only [lift, map_sub, apply_ite, map_pow, h, map_zero, Function.comp_apply,
    Equiv.swap_apply_right, Equiv.swap_apply_left, neg_eq_neg_one_mul delta, mul_pow, pow_succ, map_mul]
  split_ifs <;> ring

end
end FQHEResearch.StaticD03.Plane