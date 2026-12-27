import FQHEResearch.ChargedB02TripleOutsideSecondRow
import FQHEResearch.ChargedB02TriplePhysicalReduction
import FQHEResearch.ChargedPairReductionCoefficient
import FQHEResearch.ChargedFullPairRecurrence

namespace FQHEResearch
open Polynomial

/-- Exact pair extraction on arbitrary first-order physical rows
and an arbitrary multivariate spectator. -/
theorem chargedQPPair_reduction (q : ℕ) (w : ℂ)
    (A₀ B₀ A₁ B₁ : ℂ[X]) (H : MvPolynomial (Fin (q+2)) ℂ) :
    chargedPairReduction q w
      (chargedRowAt 0 A₀ B₀ (chargedRowAt 1 A₁ B₁ ((chargedDifference 0 1)^2*H)) -
       chargedRowAt 0 A₁ B₁ (chargedRowAt 1 A₀ B₀ ((chargedDifference 0 1)^2*H))) =
      MvPolynomial.C (4*((A₀.eval w+B₀.derivative.eval w/2)*B₁.eval w-
         (A₁.eval w+B₁.derivative.eval w/2)*B₀.eval w))*
        chargedPairSpecialize q w H := by
  have h01 : (0 : Fin (q+2))≠1 := by
    intro h; have hv := congrArg Fin.val h; change 0=1 at hv; omega
  change chargedPairSpecialize q w
    (MvPolynomial.rename (chargedCollapse 0 1)
      (chargedPartial 1
        (chargedRowAt 0 A₀ B₀ (chargedRowAt 1 A₁ B₁ ((chargedDifference 0 1)^2*H))-
          chargedRowAt 0 A₁ B₁ (chargedRowAt 1 A₀ B₀ ((chargedDifference 0 1)^2*H)))))=_
  rw [chargedRowAt_pair_coincidence 0 1 h01 A₀ B₀ A₁ B₁ H]
  have hs : 4*((A₀.eval w+B₀.derivative.eval w/2)*B₁.eval w-
      (A₁.eval w+B₁.derivative.eval w/2)*B₀.eval w)=
      4*(A₀.eval w*B₁.eval w-A₁.eval w*B₀.eval w)+
      2*(B₀.derivative.eval w*B₁.eval w-B₁.derivative.eval w*B₀.eval w) := by ring
  rw [hs]
  simp only [map_add,map_sub,map_mul,map_ofNat,chargedPairSpecialize_lift_zero,
    chargedPairSpecialize_collapse]

theorem chargedPairSpecialize_secondRowAt_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (A B C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPairSpecialize (q+1) w (chargedSecondRowAt i.succ.succ A B C H)=
      chargedSecondRowAt i A B C (chargedPairSpecialize (q+1) w H) := by
  simp only [chargedSecondRowAt,chargedRowAt,map_add,map_mul,
    chargedPairSpecialize_lift_tail,chargedPairSpecialize_partial_tail]

/-- A physical pair may be removed while all remaining second-order
rows are retained as actual differential operators. -/
theorem chargedPairReduction_secondRowAt_tail {q : ℕ} (w : ℂ) (i : Fin (q+1))
    (A B C : ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPairReduction (q+1) w (chargedSecondRowAt i.succ.succ A B C H)=
      chargedSecondRowAt i A B C (chargedPairReduction (q+1) w H) := by
  have h1 : i.succ.succ≠(1 : Fin (q+3)) := by
    intro he
    have hv := congrArg Fin.val he
    change i.val+1+1=1 at hv
    omega
  change chargedPairSpecialize (q+1) w
    (MvPolynomial.rename (chargedCollapse 0 1)
      (chargedPartial 1 (chargedSecondRowAt i.succ.succ A B C H)))=
    chargedSecondRowAt i A B C
      (chargedPairSpecialize (q+1) w (MvPolynomial.rename (chargedCollapse 0 1) (chargedPartial 1 H)))
  rw [chargedPairSpecialize_collapse,chargedPairSpecialize_collapse,
    chargedPartial_secondRowAt_other 1 _ h1,chargedPairSpecialize_secondRowAt_tail]

/-- An antisymmetric trimer with no second-order row has no relative
degree-three amplitude, for ANY spectator polynomial. -/
theorem chargedQPTriple_noHigh (q : ℕ) (w : ℂ)
    (A B : Fin 3→ℂ[X]) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedTripleExtract q w (chargedTriplePhysicalAlternating q A B 0 H)=0 := by
  rw [chargedTriplePhysical_reduction]
  simp

end FQHEResearch
