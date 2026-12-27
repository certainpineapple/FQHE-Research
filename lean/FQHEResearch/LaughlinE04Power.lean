import FQHEResearch.LaughlinE04Flow
import FQHEResearch.LaughlinE04Words
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open PowerSeries

variable {R : Type} [CommRing R] {n : ℕ}

def word (a : ℕ → R) (w : List ℕ) := (w.map a).prod
def powers (x : Fin n → R) (k : ℕ) := ∑ i, x i ^ (k + 1)
def pw (x : Fin n → R) (w : List ℕ) := word (powers x) w

lemma word_cons (a : ℕ → R) (k : ℕ) (w) :
    word a (k :: w) = a k * word a w := by simp [word]

lemma word_mul (a b : ℕ → R) (w) :
    word (fun k => a k * b k) w = word a w * word b w := by
  induction w with
  | nil => simp [word]
  | cons i w ih => rw [word_cons, word_cons, word_cons, ih]; ring

lemma word_map {S : Type} [CommRing S] (f : R →+* S) (a : ℕ → R) (w) :
    f (word a w) = word (fun k => f (a k)) w := by
  induction w with
  | nil => simp [word]
  | cons i w ih => rw [word_cons, map_mul, ih, word_cons]

variable [Algebra ℝ R]

lemma word_scale (c : ℝ) (a : ℕ → R) (w) :
    word (fun k => c • a k) w = c ^ w.length • word a w := by
  induction w with
  | nil => simp [word]
  | cons i w ih =>
    rw [word_cons, ih, word_cons, smul_mul_assoc, mul_smul_comm, smul_smul,
        List.length_cons, pow_succ']

lemma Flow.expansion {p : PowerSeries R} {c : ℝ} {a : ℕ → R}
    (hp : Flow p (fun k => c • a k)) (d : ℕ) :
    coeff R d p = moment c d (word a) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, hp.1, moment]
      simp [word]
    | succ n =>
      rw [moment]
      have hc : ((n : ℝ) + 1) ≠ 0 := by positivity
      apply (smul_right_injective R hc)
      dsimp only
      rw [smul_smul, show ((n : ℝ)+1) * (c / (n+1)) = c by field_simp]
      conv_lhs =>
        rw [Algebra.smul_def, map_add, map_natCast, map_one, mul_comm, hp.recursion]
      rw [smul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, ih _ (by omega)]
      have hm := map_moment (LinearMap.mul ℝ R (a k.val)) c (n-k.val) (word a)
      simpa [word_cons] using congrArg (fun y => c • y) hm

end FQHEResearch.LaughlinE04
