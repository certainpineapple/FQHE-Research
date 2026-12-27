import FQHEResearch.JainA05RankStabilityShellRows

/-! Paper I, §11. The original closed shell is a nonzero scalar
multiple of the determinant in the ordered e,d,top basis. -/

open Polynomial
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA05LocalRows JainOrderedParticle JainElectronicGlobalChain JainA01OriginalHamiltonian

variable {t p : ℕ}

theorem nativeRow_eq (p : ℕ) (b : Fin (t+1) × Bool) :
    nativeRow (physicalM (t+1) p) b =
      (if isUpper b then amp t p else 1) • shellRow p b +
        (if isUpper b then (-1 : ℂ) else 0) • shellRow p (nextLower b) := by
  obtain ⟨j,b⟩ := b
  cases b
  · simp [nativeRow, isUpper, shell_lower]
  by_cases hj : j.val < t
  · have hnext : shellRow p (nextLower (j,true)) =
        (derivative (X^(j.val+1)), X^(j.val+1)) := by
      simp [nextLower, shell_lower, min_eq_left (show j.val+1 ≤ t by omega)]
    rw [hnext, shell_upper p j hj, amp_phys]
    simp only [nativeRow, isUpper, hj, decide_true, Bool.and_self, if_true, Prod.smul_mk,
      smul_zero, Prod.mk_add_mk, smul_eq_C_mul, pow_succ, derivative_mul, derivative_X,
      map_add, map_neg, map_one, map_ofNat]
    apply Prod.ext <;> dsimp <;> ring
  · have ht : j.val = t := by omega
    have hd : X * derivative (X^t : ℂ[X]) = C (t : ℂ)*X^t := by
      rw [derivative_X_pow]
      cases t <;> simp [pow_succ]
      ring
    have hc : (physicalM (t+1) p : ℂ) + 1 = ((p*(2*(t+1)-1) : ℕ) : ℂ) + t := by
      have he := amp_phys t p
      unfold amp at he
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at he
      linear_combination -he
    rw [shell_top p j hj]
    simp only [nativeRow, isUpper, lt_self_iff_false, decide_false, Bool.and_false, Bool.false_eq_true,
      if_false, if_true, one_smul, zero_smul, add_zero, ht, hc, hd, map_add, pow_succ]
    apply Prod.ext <;> dsimp <;> ring

noncomputable def orderedShell (t p : ℕ) :=
  localDet (q := 2*t+1) p (clearedPair (a:=t+1) p (2*(t+1)-1) 0)

theorem native_ordered (k : ℕ) (hp : 1 ≤ p) :
    ∃ c : ℂ, c ≠ 0 ∧ physicalNative k p = c • orderedShell (k+2) p := by
  let t := k+2
  let e : (Fin (t+1) × Bool) ≃ Fin (2*t+1+1) := particleEquiv (t+1)
  let σ : Equiv.Perm (Fin (2*t+1+1)) := e.symm.trans (shellLabel t)
  let R := shellRow p ∘ e.symm
  let g := e ∘ nextLower ∘ e.symm
  let c (i) := if isUpper (e.symm i) then amp t p else 1
  let d (i) := if isUpper (e.symm i) then (-1 : ℂ) else 0
  have hd (i) : d i ≠ 0 → d (g i) = 0 := by
    simp [d,g,isUpper,nextLower]
  have hc : ∏ i, c i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    unfold c
    split <;> simp [amp_ne_zero]
  have hσ : ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Units.ne_zero _)
  refine ⟨_,mul_ne_zero hc hσ,?_⟩
  have he : nativeRow (physicalM (t+1) p) ∘ e.symm =
      fun i => c i • R i + d i • R (g i) := by
    funext i
    simpa only [c,d,R,g,Function.comp_apply,Equiv.symm_apply_apply] using nativeRow_eq p (e.symm i)
  unfold physicalNative
  rw [unshifted_localDet]
  change localDet (q:=2*t+1) p (nativeRow (physicalM (t+1) p) ∘ e.symm) = _
  rw [he, localDet_shear hp R g c d hd, ← smul_smul]
  exact congrArg ((∏ i, c i) • ·)
    (localDet_row_perm (q:=2*t+1) p (clearedPair (a:=t+1) p (2*(t+1)-1) 0) σ)

end FQHEResearch.JainA05RankStability.Exterior
