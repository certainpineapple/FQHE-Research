import FQHEResearch.ChargedF06Candidate

/-! Evaluation on distinct real coordinates certifies the nonzero
P.24 witness at every size, including the constant three-particle case. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA02RelativeIdeal JainA02PhysicalDelta JainA02Eq14Factors
open FQHEResearch.JainDifferencePrime

noncomputable section

def realDelta (n : ℕ) (f : Fin (n+1) → ℝ) : ℝ :=
  ∏ e : Edge n, (f e.val.2 - f e.val.1)

theorem realDelta_ne (n : ℕ) {f : Fin (n+1) → ℝ} (hf : Function.Injective f) :
    realDelta n f ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro e _
  apply sub_ne_zero.mpr
  apply hf.ne
  exact ne_of_gt e.prop

theorem eval_delta (n : ℕ) (f : Fin (n+1) → ℝ) :
    eval (fun i => (f i : ℂ)) (Delta n) = (realDelta n f : ℂ) := by
  simp [Delta,realDelta,difference]

def realSeed (l : ℕ) (f : Fin (l+3) → ℝ) : ℝ :=
  (realDelta l (f ∘ Fin.castAdd 2))^2 *
    (realDelta 1 (f ∘ Fin.natAdd (l+1)))^(2*l)

theorem eval_seed (l : ℕ) (f : Fin (l+3) → ℝ) :
    eval (fun i => (f i : ℂ)) (seed l) = (realSeed l f : ℂ) := by
  unfold seed realSeed
  rw [map_mul,eval_rename,eval_rename,map_pow,map_pow]
  change eval (fun i => (((f ∘ Fin.castAdd 2) i) : ℂ)) (Delta l) ^ 2 *
    eval (fun i => (((f ∘ Fin.natAdd (l+1)) i) : ℂ)) (Delta 1) ^ (2*l) = _
  rw [eval_delta,eval_delta]
  push_cast
  rfl

theorem realSeed_pos (l : ℕ) {f : Fin (l+3) → ℝ} (hf : Function.Injective f) :
    0 < realSeed l f := by
  have h₁ := realDelta_ne l (hf.comp (Fin.castAdd_injective (l+1) 2))
  have h₂ : realDelta 1 (f ∘ Fin.natAdd (l+1)) ≠ 0 := by
    apply realDelta_ne
    intro i j h
    have he := congrArg Fin.val (hf h)
    apply Fin.ext
    change (l+1)+i.val = (l+1)+j.val at he
    omega
  exact mul_pos ((by decide : Even 2).pow_pos h₁)
    ((even_two_mul l).pow_pos h₂)

theorem symSeed_ne (l : ℕ) : symSeed l ≠ 0 := by
  let f : Fin (l+3) → ℝ := fun i => i.val
  have hf : Function.Injective f := Nat.cast_injective.comp Fin.val_injective
  have he : eval (fun i => (f i : ℂ)) (symSeed l) =
      ((∑ σ : Equiv.Perm (Fin (l+3)), realSeed l (f ∘ σ)) : ℂ) := by
    unfold symSeed
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [eval_rename,← eval_seed]
    rfl
  have hp : 0 < ∑ σ : Equiv.Perm (Fin (l+3)), realSeed l (f ∘ σ) :=
    Finset.sum_pos (fun σ _ => realSeed_pos l (hf.comp σ.injective)) Finset.univ_nonempty
  intro hz
  rw [hz,map_zero] at he
  have hh : (0:ℂ) ≠ ((∑ σ : Equiv.Perm (Fin (l+3)), realSeed l (f ∘ σ)) : ℂ) := by
    exact_mod_cast (ne_of_lt hp)
  exact hh (by simpa only [Complex.ofReal_sum] using he)

theorem omega_ne (l p : ℕ) : omega l p ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Delta_ne _)) (symSeed_ne l)

end
end FQHEResearch.OrderJump
