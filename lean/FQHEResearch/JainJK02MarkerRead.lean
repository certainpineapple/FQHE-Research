import FQHEResearch.JainJK02OneColumn
import FQHEResearch.JainK02Translate
import FQHEResearch.ChargedB02QPProductLiftCoeff

open scoped BigOperators
namespace FQHEResearch.JainJK02MarkerRead
open Polynomial JainA02RelativeIdeal JainA05Detector JainK02Translate

variable {N : ℕ}

noncomputable def allMarkers (N : ℕ) : Fin (N+1)→₀ℕ :=
  chargedExponentVector (fun _=>1)

noncomputable def markerRead (z a b : Fin (N+1)→ℂ) (F : P N) : ℂ :=
  MvPolynomial.coeff (allMarkers N)
    ((∏ i, (MvPolynomial.C (a i)*MvPolynomial.X i+MvPolynomial.C (b i)))*shift z F)

theorem markerRead_add (z a b : Fin (N+1)→ℂ) (F G : P N) :
    markerRead z a b (F+G)=markerRead z a b F+markerRead z a b G := by
  simp [markerRead,map_add,mul_add,MvPolynomial.coeff_add]

theorem markerRead_C_mul (z a b : Fin (N+1)→ℂ) (c : ℂ) (F : P N) :
    markerRead z a b (MvPolynomial.C c*F)=c*markerRead z a b F := by
  unfold markerRead
  rw [map_mul,shift_C,← mul_assoc,mul_comm _ (MvPolynomial.C c),mul_assoc,MvPolynomial.coeff_C_mul]

/-- Exact full marker readout on a product of physical
one-coordinate polynomials, with the first marker exponent
in every coordinate. This is the finite tensor product of the
one-column identity, not a formal derivative proxy. -/
theorem markerRead_product (z a b : Fin (N+1)→ℂ) (p : Fin (N+1)→ℂ[X]) :
    markerRead z a b (∏ i,chargedLiftRow i (p i)) =
      ∏ i, (a i*(p i).eval (z i)+b i*(p i).derivative.eval (z i)) := by
  let g : Fin (N+1)→ℂ[X] := fun i=>(C (a i)*X+C (b i))*((p i).comp (X+C (z i)))
  have he : (∏ i, (MvPolynomial.C (a i)*MvPolynomial.X i+MvPolynomial.C (b i)))*shift z (∏ i,chargedLiftRow i (p i))=
      ∏ i,chargedLiftRow i (g i) := by
    rw [map_prod]
    simp_rw [lift_shift]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [g,JainK02Lead.taylor,chargedLiftRow,Polynomial.eval₂_mul,Polynomial.eval₂_add]
  unfold markerRead
  rw [he]
  let D := (∑ i,(g i).natDegree)+1
  have hD (i : Fin (N+1)) : (g i).natDegree≤D := by
    have hsum : (g i).natDegree≤∑ j : Fin (N+1),(g j).natDegree :=
      Finset.single_le_sum (f:=fun j : Fin (N+1)=>(g j).natDegree)
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    change (g i).natDegree≤(∑ j : Fin (N+1),(g j).natDegree)+1
    exact hsum.trans (Nat.le_add_right _ _)
  let j : Fin (N+1)→Fin (D+1) := fun _=>⟨1,by dsimp [D]; omega⟩
  have hj : chargedExponentVector (fun i=>(j i).val)=allMarkers N := rfl
  rw [← hj,chargedQPProductLift_coeff g hD j]
  apply Finset.prod_congr rfl
  intro i _
  exact JainJK02OneColumn.first_marker_coeff (z i) (a i) (b i) (p i)

end FQHEResearch.JainJK02MarkerRead
