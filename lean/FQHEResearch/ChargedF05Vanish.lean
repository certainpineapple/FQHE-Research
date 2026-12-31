import FQHEResearch.ChargedF05ReadTwo
import FQHEResearch.JainA05SingleLiftZero
import FQHEResearch.JainA05FiveRead

/-! One zero pair in a symmetric residual gives two full
Vandermondes. No restriction on the number of free columns. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05RowPermutation JainA02PhysicalDelta JainA05SingleLift

variable {n : ℕ}

theorem eval_pair (x : Fin (n+2) → ℂ) (h : x 0 = x 1) (F : V (n+2)) :
    eval (fun i => x i.succ.succ) (chargedPairSpecialize n (x 0) F) = eval x F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [chargedPairSpecialize_C]
  | add F G hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X F i hf =>
    rw [map_mul,map_mul,hf,map_mul,eval_X]
    congr 1
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun i => ?_) l) i
    · rw [chargedPairSpecialize_X_zero,eval_C]
    · rw [Fin.succ_zero_eq_one,chargedPairSpecialize_X_one,eval_C,h]
    · rw [chargedPairSpecialize_X_tail,eval_X]

theorem collapse_zero {F : V (n+2)} (hs : Sym F)
    (hz : ∀ w, chargedPairSpecialize n w F = 0)
    (i l : Fin (n+2)) (h : i < l) : rename (chargedCollapse i l) F = 0 := by
  obtain ⟨σ,h₀,h₁⟩ := send_two (show (0 : Fin (n+2)) ≠ 1 by simp) h.ne
  apply MvPolynomial.funext
  intro x
  let y := x ∘ chargedCollapse i l ∘ σ
  have he : y 0 = y 1 := by simp [y,chargedCollapse,h₀,h₁,h.ne]
  rw [← hs σ,rename_rename,eval_rename,← eval_pair y he,hz,map_zero,map_zero]

theorem delta_swap (n : ℕ) (σ : Perm (Fin (n+1))) :
    rename σ chargedVandermonde = ((Perm.sign σ:ℤ) : V (n+1)) * chargedVandermonde := by
  rw [charged_eq_Delta,Delta_rename]

theorem delta_ne (n : ℕ) : (chargedVandermonde : V n) ≠ 0 := by
  simpa [base] using base_ne 0 n

theorem symmetric_square {F : V (n+2)} (hs : Sym F)
    (hz : ∀ w, chargedPairSpecialize n w F = 0) :
    ∃ T, Sym T ∧ F = (chargedVandermonde : V (n+2))^2 * T := by
  obtain ⟨G,hG⟩ := chargedVandermonde_dvd_of_coincidences F (collapse_zero hs hz)
  have hd : chargedVandermonde ∣ G := by
    apply chargedVandermonde_dvd_of_coincidences
    intro i l h
    have hg : rename (swap i l) G = -G := by
      have he := hs (swap i l)
      rw [hG,map_mul,delta_swap,Perm.sign_swap h.ne] at he
      rw [show ((((-1 : ℤˣ) : ℤ)) : V (n+2)) = -1 by simp,
        neg_one_mul,neg_mul,neg_eq_iff_eq_neg,← mul_neg] at he
      exact mul_left_cancel₀ (delta_ne _) he
    have e : chargedCollapse i l ∘ swap i l = chargedCollapse i l := by
      funext a
      by_cases hi : a = i
      · subst a; simp [chargedCollapse,h.ne]
      by_cases hl : a = l
      · subst a; simp [chargedCollapse,h.ne]
      simp [swap_apply_of_ne_of_ne hi hl]
    have eq := congrArg (rename (chargedCollapse i l)) hg
    rw [rename_rename,e,map_neg] at eq
    apply smul_right_injective _ (show (2:ℂ) ≠ 0 by norm_num)
    simp only [smul_zero,two_smul]
    exact add_eq_zero_iff_eq_neg.mpr eq
  obtain ⟨T,rfl⟩ := hd
  rw [← mul_assoc,← pow_two] at hG
  refine ⟨T,?_,hG⟩
  intro σ
  have he := hs σ
  rw [hG,map_mul,map_pow,delta_swap,mul_pow] at he
  rcases Int.units_eq_one_or (Perm.sign σ) with h|h <;>
    simp [h,delta_ne] at he <;> exact he

end FQHEResearch.OrbitalWindow.Mark
