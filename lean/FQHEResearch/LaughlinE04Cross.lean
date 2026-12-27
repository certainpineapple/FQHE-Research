import FQHEResearch.LaughlinE04Detection
import Mathlib.Algebra.Polynomial.Eval.Defs

noncomputable section
open Finset
namespace FQHEResearch.LaughlinE04

open MvPolynomial

/-- South variables outside, north variables in the coefficient ring. -/
abbrev PairRing (a b : ℕ) := MvPolynomial (Fin b) (P a)
def north (a b : ℕ) : P a →+* PairRing a b := C
def south (a b : ℕ) : P b →+* PairRing a b := MvPolynomial.map C
def xCoord (a b : ℕ) (i : Fin a) := north a b (X i)
def yCoord (a b : ℕ) (j : Fin b) : PairRing a b := X j

def mixed (a b m : ℕ) : PairRing a b :=
  ∏ j, (∏ i, (1 - xCoord a b i * yCoord a b j)) ^ m

def marked (a b m : ℕ) : Polynomial (PairRing a b) :=
  ∏ j, (∏ i, (1 - Polynomial.X * Polynomial.C (xCoord a b i * yCoord a b j))) ^ m

def simpleTensor (a b : ℕ) (w : List ℕ) :=
  north a b (ps a w) * south a b (ps b w)

lemma map_ps {R : Type} [CommRing R] {n : ℕ} (f : P n →+* R) (w : List ℕ) :
    f (ps n w) = pw (fun i => f (X i)) w := by
  rw [ps, pw, word_map]
  simp only [pw, powers, map_sum, map_pow]
  rfl

theorem marked_coeff (a b m d : ℕ) :
    (marked a b m).coeff d = moment (-(m : ℝ)) d (simpleTensor a b) := by
  have hh := kernel_expansion (xCoord a b) (yCoord a b) (-(m:ℝ))
    (fun z => elementary z ^ m) (fun z => flow_elementary z m) d
  have he : ((marked a b m) : PowerSeries (PairRing a b)) =
      ∏ j, elementary (fun i => xCoord a b i * yCoord a b j) ^ m := by
    change Polynomial.coeToPowerSeries.ringHom (marked a b m) = _
    simp only [marked, map_prod, map_pow, map_sub, map_one, map_mul]
    simp [elementary, forward]
  rw [← Polynomial.coeff_coe, he, hh]
  apply moment_congr
  intro w _
  rw [simpleTensor, map_ps, map_ps]
  simp [xCoord, yCoord, south]
  rfl

theorem mixed_expansion (a b m : ℕ) :
    mixed a b m = ∑ d ∈ (marked a b m).support, moment (-(m : ℝ)) d (simpleTensor a b) := by
  simp_rw [← marked_coeff]
  have hh := Polynomial.eval_eq_sum (p := marked a b m) (x := 1)
  rw [show Polynomial.eval 1 (marked a b m) = mixed a b m by
    simp [marked, mixed, Polynomial.eval_prod]] at hh
  simpa [Polynomial.sum] using hh

end FQHEResearch.LaughlinE04
