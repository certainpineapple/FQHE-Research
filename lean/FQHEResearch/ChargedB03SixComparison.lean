import FQHEResearch.ChargedB03SixRows
import FQHEResearch.ChargedB03Shape
import FQHEResearch.ChargedB03SixFunctional

/-! B.18–21 on the maximal-pair face. The coefficient v⁹x²y⁷
directly recovers d₀ from the reordered labelled monomials. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Six
open JainA02RelativeIdeal JainA02PhysicalDelta

variable {F : P 5}

theorem Seed.low (H : Seed F) (x y : ℕ) :
    take 6 x y (fuse F) = 2*entry F 2 4 x y + entry F 3 3 x y := by
  have he := H.short 6 x y 2 2 (by decide) (by intros; omega)
  norm_num [Finset.sum_range_succ] at he
  rw [take,he,H.ab 4 2]
  ring

theorem Seed.nine (H : Seed F) : take 9 2 7 (fuse F) = 2*entry F 2 4 5 7 := by
  have he := H.short 9 2 7 4 1 (by decide) (by intros; omega)
  norm_num [Finset.sum_range_succ] at he
  rw [take,he,H.ab 5 4,H.bx 4 5,H.ab 4 2]
  ring

theorem Seed.twelve (H : Seed F) :
    take 12 2 4 (fuse F) = 2*entry F 2 4 5 7 + entry F 2 4 6 6 := by
  have he := H.short 12 2 4 5 2 (by decide) (by intros; omega)
  norm_num [Finset.sum_range_succ] at he
  rw [take,he,H.ab 7 5,H.cross 5 7,H.cross 6 6]
  ring

theorem Seed.identity (H : Seed F) (m : ℕ) (A B : ℂ)
    (hs : fuse F = shape A B) (hz : test (m+1) (Delta 5 ^ m * F) = 0) :
    A + (gamma (m+1):ℂ)*(A+B) = 0 := by
  obtain ⟨h1,h2,h3,h4⟩ := shape_coeff A B
  rw [← hs,H.low] at h1 h2
  rw [← hs,H.nine] at h3
  rw [← hs,H.twelve] at h4
  refine test_zero m H.order A B ?_ ?_ ?_ ?_ hz
  · change entry F 2 4 5 7 = _
    linear_combination h3/2
  · change entry F 2 4 6 6 = _
    linear_combination h4-h3
  · change entry F 3 3 5 7 = _
    linear_combination h1-h3
  · change entry F 3 3 6 6 = _
    linear_combination h2-2*h4+2*h3

end FQHEResearch.SingleHole.Six
