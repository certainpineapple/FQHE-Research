import FQHEResearch.JainA05RowPermutation
import FQHEResearch.ChargedB01PowerPairSum
import FQHEResearch.ChargedFullSymbolicRecurrence

/-! Paper I, §9. The two row covectors of the local pair jet,
with no shell or degree restriction. Derivative readout includes
the factorial of the extracted Taylor order. -/

open MvPolynomial
namespace FQHEResearch.JainA05PairJet
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA02RelativeIdeal

variable {q p : ℕ}

noncomputable def left (p : ℕ) (w : ℂ) (r : Row) : ℂ :=
  r.1.eval w + c p * r.2.derivative.eval w

noncomputable def right (w : ℂ) (r : Row) : ℂ := r.2.eval w

@[simp] theorem left_E (p : ℕ) (w : ℂ) (f : Polynomial ℂ) :
    left p w (E f) = f.eval w := by simp [left,E]

@[simp] theorem left_D (p : ℕ) (w : ℂ) (g : Polynomial ℂ) :
    left p w (D p g) = 0 := by simp [left,D]

@[simp] theorem right_E (w : ℂ) (f : Polynomial ℂ) :
    right w (E f) = 0 := by simp [right,E]

@[simp] theorem right_D (p : ℕ) (w : ℂ) (g : Polynomial ℂ) :
    right w (D p g) = g.eval w := rfl

theorem jet_scalar (p : ℕ) (w : ℂ) (r t : Row) :
    2*(p:ℂ)*(r.1.eval w*t.2.eval w-t.1.eval w*r.2.eval w) +
    (p:ℂ)*((p:ℂ)-1)*(r.2.derivative.eval w*t.2.eval w-t.2.derivative.eval w*r.2.eval w) =
    2*(p:ℂ)*(left p w r*right w t-left p w t*right w r) := by
  unfold left right c
  ring

/-- The pair relative order p−1 sees the alternating product
of f and g for rows E(f)+D(g), times 2p. -/
theorem jet (hp : 1 ≤ p) (w : ℂ) (r t : Row)
    (H : MvPolynomial (Fin (q+2)) ℂ) :
    chargedPowerPairReduction p q w
      (localRow r 0 (localRow t 1 ((chargedDifference 0 1)^p*H)) -
       localRow t 0 (localRow r 1 ((chargedDifference 0 1)^p*H))) =
      (chargedPowerPairScalar p 1 * (left p w r*right w t-left p w t*right w r)) •
        chargedPairSpecialize q w H := by
  have hne : (0:Fin (q+2)) ≠ 1 := by
    intro e
    have he := congrArg Fin.val e
    change 0=1 at he
    omega
  have he := congrArg (chargedPairSpecialize q w)
    (chargedPowerPair_diagonal_extract 0 1 hne p hp r.1 r.2 t.1 t.2 H)
  simp only [chargedPairSpecialize_collapse,map_mul,map_add,map_sub,
    chargedPairSpecialize_C,chargedPairSpecialize_lift_zero] at he
  simp only [localRow_apply]
  change chargedPairSpecialize q w (chargedPowerDiff 1 (p-1) _) = _
  rw [he,Algebra.smul_def,MvPolynomial.algebraMap_eq]
  have hs := congrArg (C : ℂ →+* MvPolynomial (Fin q) ℂ) (jet_scalar p w r t)
  simp only [map_add,map_mul,map_sub,map_ofNat,map_natCast] at hs
  unfold chargedPowerPairScalar
  simp only [map_mul,map_sub,map_ofNat,map_natCast]
  rw [hs,map_one]
  ring

theorem divided_jet (p : ℕ) (w : ℂ) (H : MvPolynomial (Fin (q+2)) ℂ) :
    chargedPowerPairReduction p q w ((chargedDifference 0 1)^(p-1)*H) =
      ((p-1).factorial:ℂ) • chargedPairSpecialize q w H := by
  have hne : (0:Fin (q+2)) ≠ 1 := by
    intro e
    have he := congrArg Fin.val e
    change 0=1 at he
    omega
  have he := congrArg (chargedPairSpecialize q w)
    (chargedPowerDiff_diagonal 0 1 hne (p-1) (p-1) le_rfl H)
  rw [if_pos rfl,map_mul,chargedPairSpecialize_C] at he
  simp only [chargedPairSpecialize_collapse] at he
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  exact he

end FQHEResearch.JainA05PairJet
