import FQHEResearch.LaughlinE02Labels
import Mathlib.Algebra.Order.Rearrangement

/-! An anti-diagonal product uniquely minimizes the second moment
among all terms of a Hankel minor with increasing column indices. -/

open Equiv
namespace FQHEResearch.Laughlin.Boson

variable {a : ℕ}

def moment (x : Exp a) := ∑ i, (x i)^2

theorem moment_eq {x y : Exp a} (h : mark x = mark y) : moment x = moment y := by
  simpa only [mark_sum, moment] using congrArg (Finsupp.weight (fun j : ℕ => j^2)) h

theorem moment_add (f g : Exp a) :
    moment (f+g) = moment f + moment g + 2 * ∑ i, f i * g i := by
  rw [moment, moment, moment, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  ring

theorem moment_min {f g : Exp a} (hf : Antitone f) (hg : StrictMono g)
    (τ : Perm (Fin a)) (h : moment ((f ∘ τ)+g) ≤ moment (f+g)) : f ∘ τ = f := by
  have hp := hf.antivary hg.monotone
  have hm : moment (f ∘ τ) = moment f := Equiv.sum_comp τ (fun i => (f i)^2)
  rw [moment_add, moment_add, hm] at h
  have hl : ∑ i, f i * g i ≤ ∑ i, f (τ i) * g i :=
    hp.sum_mul_le_sum_comp_perm_mul
  have he : ∑ i, f (τ i) * g i = ∑ i, f i * g i := by
    simp only [Function.comp_apply] at h
    omega
  have hv : Antivary (f ∘ τ) g := hp.sum_comp_perm_mul_eq_sum_mul_iff.mp he
  have hs : Antitone (f ∘ τ) := by
    intro i j hij
    rcases hij.lt_or_eq with hi|hi
    · exact hv (hg hi)
    · rw [hi]
  exact Tuple.unique_antitone (σ := τ) (τ := Equiv.refl _) hs hf

end FQHEResearch.Laughlin.Boson
