import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

namespace FQHEResearch
open Polynomial

/-- Distinct evaluation points in a Finset cannot all be roots of a
nonzero polynomial of strictly smaller degree. -/
theorem chargedPolynomial_eq_zero_of_card_roots
    (p : ℂ[X]) (S : Finset ℂ) (hd : p.natDegree < S.card)
    (hzero : ∀ w ∈ S, p.eval w = 0) : p=0 := by
  classical
  by_contra hp
  have hsub : S ⊆ p.roots.toFinset := by
    intro w hw
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hzero w hw))
  have hc : S.card ≤ p.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))
  exact (not_le_of_gt hd) hc

/-- Paper II L195–207, q=1. W clears the pole denominator; the actual
constant is γ=7/2, but any nonzero scalar works for this step.
B=G−X*F. The bound on B is the degree r+1 < h of the original proof. -/
theorem chargedResidue_one_variable
    (W F G : ℂ[X]) (S : Finset ℂ) (κ γ : ℂ)
    (hκ : κ≠0) (hγ : γ≠0) (hW : W≠0)
    (hroots : ∀ w ∈ S, W.eval w=0)
    (hsimple : ∀ w ∈ S, W.derivative.eval w≠0)
    (hdeg : (G-X*F).natDegree < S.card)
    (hzero : W*(C κ*F-C (1/2)*(G-X*F).derivative) +
      C γ*W.derivative*(G-X*F)=0) :
    F=0 ∧ G=0 := by
  let B := G-X*F
  have hB : B=0 := by
    apply chargedPolynomial_eq_zero_of_card_roots B S hdeg
    intro w hw
    have hh := congrArg (fun p : ℂ[X] => p.eval w) hzero
    change (W*(C κ*F-C (1/2)*B.derivative) +
      C γ*W.derivative*B).eval w = (0 : ℂ[X]).eval w at hh
    have hh' : γ * W.derivative.eval w * B.eval w = 0 := by
      simpa [hroots w hw] using hh
    exact (mul_eq_zero.mp hh').resolve_left (mul_ne_zero hγ (hsimple w hw))
  change W*(C κ*F-C (1/2)*B.derivative)+C γ*W.derivative*B=0 at hzero
  rw [hB] at hzero
  simp only [derivative_zero, mul_zero, sub_zero, add_zero] at hzero
  have hF : F=0 := (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hW)).resolve_left
    (by simpa using hκ)
  refine ⟨hF,?_⟩
  simpa [B,hF] using hB

end FQHEResearch
