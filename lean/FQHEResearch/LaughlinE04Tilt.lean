import FQHEResearch.LaughlinE04Power

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem moment_scale (c t : ℝ) (d : ℕ) (f : List ℕ → V) :
    moment c d (fun w => t ^ w.length • f w) = moment (c*t) d f := by
  induction d using Nat.strong_induction_on generalizing f with
  | h d ih =>
    cases d with
    | zero => rw [moment, moment]; simp
    | succ n =>
      rw [moment, moment]
      have aux (k : Fin (n+1)) :
          moment c (n-k.val) (fun w => t ^ (k.val :: w).length • f (k.val :: w)) =
          t • moment (c*t) (n-k.val) (fun w => f (k.val :: w)) := by
        rw [← ih _ (by omega)]
        have h := map_moment (t • LinearMap.id : V →ₗ[ℝ] V) c (n-k.val)
          (fun w => t ^ w.length • f (k.val :: w))
        simpa only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, List.length_cons,
          pow_succ'] using h.symm
      simp_rw [aux]
      rw [← smul_sum, smul_smul, div_mul_eq_mul_div]

variable {R : Type} [CommRing R] [Algebra ℝ R]

lemma moment_word_scale (c t : ℝ) (d : ℕ) (a : ℕ → R) :
    moment c d (word (fun k => t • a k)) = moment (c*t) d (word a) := by
  rw [← moment_scale]
  exact moment_congr _ _ fun w _ => word_scale t a w

omit [Algebra ℝ R] in
lemma word_local (a b : ℕ → R) (n : ℕ) (h : ∀ i < n, a i = b i)
    (w) (hw : wt w ≤ n) : word a w = word b w := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    rw [wt] at hw
    rw [word_cons, word_cons, h _ (by omega), ih (by omega)]

/-- The last term of the composition recursion recovers the next power sum. -/
theorem moment_unique (c : ℝ) (hc : c ≠ 0) (a b : ℕ → R)
    (h : ∀ d, moment c d (word a) = moment c d (word b)) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have H := h (n+1)
    rw [moment, moment, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at H
    have hsmall :
        (∑ k : Fin n, moment c (n-k.val) (fun w => word a (k.val :: w))) =
         ∑ k : Fin n, moment c (n-k.val) (fun w => word b (k.val :: w)) := by
      refine sum_congr rfl fun k _ => moment_congr _ _ fun w hw => ?_
      rw [word_cons, word_cons, ih _ k.isLt, word_local a b n ih w (by omega)]
    have hne : c / ((n : ℝ) + 1) ≠ 0 := div_ne_zero hc (by positivity)
    have H' := smul_right_injective R hne H
    simp only [Fin.coe_castSucc, Fin.val_last, Nat.sub_self, hsmall, add_right_inj] at H'
    rw [moment, moment] at H'
    simpa [word] using H'

end FQHEResearch.LaughlinE04
