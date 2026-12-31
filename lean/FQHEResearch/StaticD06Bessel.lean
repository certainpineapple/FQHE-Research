import FQHEResearch.StaticD06Basis

/-! Pythagorean identity for all three matching bands together. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05.Four MvPolynomial
open scoped InnerProductSpace
noncomputable section

variable {p M : ℕ}

theorem pairing_synthesis (p M : ℕ) (x : Band) (f : P 4) :
    pairing M (synth p M x) f =
      ∑ s ∈ slots p, star (x s) * pairing M (basis M s) f := by
  rw [← pairing_swap,synth,pairing_sum,star_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pairing_swap,pairing_left]

theorem square_sum (p : ℕ) (x : Band) :
    ∑ s ∈ slots p, star (x s) * x s = (bandMass p x : ℂ) := by
  rw [bandMass,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj,Complex.sq_norm]

theorem synth_mass (hm : 2*cutoff p < M) (x : Band) :
    fockMass M (synth p M x) = bandMass p x := by
  apply Complex.ofReal_injective
  rw [← pairing_self,pairing_synthesis,← square_sum]
  exact Finset.sum_congr rfl fun s hs => by rw [pairing_synth hm x hs]

theorem projection_mass (p M : ℕ) (f : P 4) :
    pairing M (synth p M (analyze p M f)) f = (bandMass p (analyze p M f) : ℂ) := by
  rw [pairing_synthesis,← square_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [analyze,if_pos hs]

theorem subtract_mass (M : ℕ) (f g : P 4) :
    (fockMass M (f-g) : ℂ) = fockMass M f + (fockMass M g : ℂ) -
      (pairing M g f + star (pairing M g f)) := by
  rw [pairing_swap,← pairing_self,← pairing_self,← pairing_self]
  simp only [pairing,map_sub,inner_sub_left,inner_sub_right]
  ring

theorem pythagoras (hm : 2*cutoff p < M) (f : P 4) :
    fockMass M (f - synth p M (analyze p M f)) =
      fockMass M f - bandMass p (analyze p M f) := by
  apply Complex.ofReal_injective
  rw [subtract_mass,projection_mass,synth_mass hm,Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_sub]
  ring

theorem fockMass_nonneg (M : ℕ) (f : P 4) : 0 ≤ fockMass M f :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem bessel (hm : 2*cutoff p < M) (f : P 4) :
    bandMass p (analyze p M f) ≤ fockMass M f := by
  rw [← sub_nonneg,← pythagoras hm]
  exact fockMass_nonneg _ _

end
end FQHEResearch.StaticD06
