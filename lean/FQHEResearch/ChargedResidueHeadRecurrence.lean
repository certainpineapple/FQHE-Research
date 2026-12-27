import FQHEResearch.ChargedResidueHeadRow
import FQHEResearch.ChargedTransformPermutation

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedResidueInput_C_mul {n : ℕ} (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    chargedResidueInput (MvPolynomial.C c*p)=MvPolynomial.C c*chargedResidueInput p := by
  simp only [chargedResidueInput,map_mul,MvPolynomial.rename_C]
  ring

theorem chargedResidueInput_sub {n : ℕ} (p r : MvPolynomial (Fin n) ℂ) :
    chargedResidueInput (p-r)=chargedResidueInput p-chargedResidueInput r := by
  apply eq_sub_of_add_eq
  rw [←chargedResidueInput_add,sub_add_cancel]

theorem chargedResidueComponent_sum {R : Type*} [AddCommMonoid R] (n : ℕ)
    (F : (Fin (n+1)→Fin 2)→R) :
    (∑ ε,F ε)=∑ u : Fin n→Fin 2,(F (Fin.cons 0 u)+F (Fin.cons 1 u)) := by
  classical
  calc
    _=∑ x : Fin 2 × (Fin n→Fin 2), F (chargedConsEquiv (Fin 2) n x) := by
      symm
      exact Fintype.sum_equiv (chargedConsEquiv (Fin 2) n) _ _ (fun x=>rfl)
    _=∑ b : Fin 2,∑ u : Fin n→Fin 2,F (Fin.cons b u) := by
      rw [Fintype.sum_prod_type (fun x=>F (chargedConsEquiv (Fin 2) n x))]
      rfl
    _=_ := by rw [Finset.sum_comm]; simp only [Fin.sum_univ_two]

theorem chargedResidueHead_pole_components {n : ℕ} (κ w : ℂ) (W N : ℂ[X])
    (hW : W.eval w=0)
    (R : (Fin (n+2)→Fin 2)→MvPolynomial (Fin (n+2)) ℂ)
    (ε : Fin (n+1)→Fin 2) :
    let p0 := chargedResidueRows κ W N (Fin.cons 0 ε) (List.finRange (n+2))
      (chargedResidueInput (R (Fin.cons 0 ε)))
    let p1 := chargedResidueRows κ W N (Fin.cons 1 ε) (List.finRange (n+2))
      (chargedResidueInput (R (Fin.cons 1 ε)))
    chargedPairSpecialize (chargedDoubleDim (n+1)) w p0+
      chargedPairSpecialize (chargedDoubleDim (n+1)) w p1 =
      MvPolynomial.C (N.eval w)*
      chargedResidueRows κ W N ε (List.finRange (n+1))
        (@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance (chargedCrossList w (List.finRange (n+1))) (chargedResidueInput (chargedResidueHeadB R w ε))) := by
  classical
  dsimp only
  rw [List.finRange_succ_eq_map]
  simp only [chargedResidueRows,Fin.cons_zero]
  rw [chargedResidueLocalRow_pole0 κ w W N hW,chargedResidueLocalRow_pole1 κ w W N hW,
    chargedResidueRows_tail_specialize,chargedResidueRows_tail_specialize,
    chargedResidueInput_head_pair,chargedResidueInput_head_pair]
  unfold chargedResidueHeadB chargedResidueHeadF
  rw [chargedResidueInput_sub,chargedResidueInput_C_mul]
  let Q := MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ
  let K : Q := chargedCrossList w (List.finRange (n+1))
  let P0 : Q := chargedResidueInput (chargedResidueHeadSpecialize (n+1) w (R (Fin.cons 0 ε)))
  let P1 : Q := chargedResidueInput (chargedResidueHeadSpecialize (n+1) w (R (Fin.cons 1 ε)))
  let f : Q → Q := fun P=>chargedResidueRows κ W N ε (List.finRange (n+1)) P
  change -(MvPolynomial.C (w*N.eval w) : Q)*f (K*P0)+(MvPolynomial.C (N.eval w) : Q)*f (K*P1) = (MvPolynomial.C (N.eval w) : Q)*f (K*(P1-MvPolynomial.C w*P0))
  have hf (P P' : Q) : f (P-P')=f P-f P' := chargedResidueRows_sub κ W N ε _ P P'
  have hc (P : Q) : f (MvPolynomial.C w*P)=MvPolynomial.C w*f P := chargedResidueRows_C_mul κ w W N ε _ P
  rw [mul_sub,show K*(MvPolynomial.C w*P0)=MvPolynomial.C w*(K*P0) by ring,hf,hc,map_mul]
  ring


theorem chargedResidueProjection_head_existing {n : ℕ} (κ w : ℂ) (W0 N : ℂ[X])
    (R : (Fin (n+2)→Fin 2)→MvPolynomial (Fin (n+2)) ℂ) :
    chargedResidueHeadSpecialize (n+1) w
      (chargedClearedResidueProjection κ ((X-C w)*W0) N R) =
      MvPolynomial.C (N.eval w)*
        (∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^3)*
        chargedClearedResidueProjection κ ((X-C w)*W0) (N+C (3/2)*W0)
          (chargedResidueHeadB R w) := by
  classical
  have hW : ((X-C w)*W0).eval w=0 := by simp
  unfold chargedClearedResidueProjection
  simp only [map_sum,chargedHeadSpecialize_diag]
  rw [chargedResidueComponent_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ε hε
  rw [←map_add]
  have he := chargedResidueHead_pole_components κ w ((X-C w)*W0) N hW R ε
  refine (congrArg (MvPolynomial.rename (chargedDoubleDiag (n+1))) he).trans ?_
  rw [map_mul,MvPolynomial.rename_C]
  have hd := chargedCrossList_diag_existing κ w W0 N ε (List.finRange (n+1)) (List.nodup_finRange _) (chargedResidueInput (chargedResidueHeadB R w ε))
  refine (congrArg (fun p : MvPolynomial (Fin (n+1)) ℂ => MvPolynomial.C (N.eval w)*p) hd).trans ?_
  have hs : (List.finRange (n+1)).toFinset=Finset.univ := by ext i; simp
  rw [hs]
  ring


theorem chargedResidueHead_fresh_components {n : ℕ} (κ w : ℂ) (W N : ℂ[X])
    (R : (Fin (n+2)→Fin 2)→MvPolynomial (Fin (n+2)) ℂ)
    (hB : ∀ ε : Fin (n+1)→Fin 2,R (Fin.cons 1 ε)=MvPolynomial.X 0*R (Fin.cons 0 ε))
    (ε : Fin (n+1)→Fin 2) :
    let p0 := chargedResidueRows κ W N (Fin.cons 0 ε) (List.finRange (n+2))
      (chargedResidueInput (R (Fin.cons 0 ε)))
    let p1 := chargedResidueRows κ W N (Fin.cons 1 ε) (List.finRange (n+2))
      (chargedResidueInput (R (Fin.cons 1 ε)))
    chargedPairSpecialize (chargedDoubleDim (n+1)) w p0+
      chargedPairSpecialize (chargedDoubleDim (n+1)) w p1 =
      MvPolynomial.C (κ*W.eval w)*
      chargedResidueRows κ W N ε (List.finRange (n+1))
        (@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance (chargedCrossList w (List.finRange (n+1))) (chargedResidueInput (chargedResidueHeadF R w ε))) := by
  classical
  dsimp only
  rw [List.finRange_succ_eq_map]
  simp only [chargedResidueRows,Fin.cons_zero]
  rw [hB ε,chargedResidueInput_headX]
  have hx : (chargedDoubleSlot (n+2) 0 0 : Fin (chargedDoubleDim (n+1)+1+1)) = (0 : Fin (chargedDoubleDim (n+1)+1+1)) := rfl
  rw [hx,chargedResidueRows_tail_headX,chargedResidueRows_tail_component κ W N 1 0]
  rw [←map_add]
  have hc := chargedResidueLocalRow_head_cancel κ W N (chargedResidueRows κ W N (Fin.cons 0 ε) ((List.finRange (n+1)).map Fin.succ) (chargedResidueInput (R (Fin.cons 0 ε))))
  refine (congrArg (chargedPairSpecialize (chargedDoubleDim (n+1)) w) hc).trans ?_
  simp only [map_mul,chargedPairSpecialize_C,chargedDoubleSlot,Fin.cases_zero,if_pos rfl,
    chargedPairSpecialize_lift_zero,chargedResidueRows_tail_specialize,chargedResidueInput_head_pair,
    chargedResidueHeadF,map_mul]

theorem chargedResidueProjection_head_fresh {n : ℕ} (κ w : ℂ) (W N : ℂ[X])
    (R : (Fin (n+2)→Fin 2)→MvPolynomial (Fin (n+2)) ℂ)
    (hB : ∀ ε : Fin (n+1)→Fin 2,R (Fin.cons 1 ε)=MvPolynomial.X 0*R (Fin.cons 0 ε)) :
    chargedResidueHeadSpecialize (n+1) w (chargedClearedResidueProjection κ W N R) =
      MvPolynomial.C (κ*W.eval w)*
        (∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^2)*
        chargedClearedResidueProjection κ ((X-C w)*W) ((X-C w)*N+C (3/2)*W)
          (chargedResidueHeadF R w) := by
  classical
  unfold chargedClearedResidueProjection
  simp only [map_sum,chargedHeadSpecialize_diag]
  rw [chargedResidueComponent_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ε hε
  rw [←map_add]
  have he := chargedResidueHead_fresh_components κ w W N R hB ε
  refine (congrArg (MvPolynomial.rename (chargedDoubleDiag (n+1))) he).trans ?_
  rw [map_mul,MvPolynomial.rename_C]
  have hd := chargedCrossList_diag_fresh κ w W N ε (List.finRange (n+1)) (List.nodup_finRange _) (chargedResidueInput (chargedResidueHeadF R w ε))
  refine (congrArg (fun p : MvPolynomial (Fin (n+1)) ℂ => MvPolynomial.C (κ*W.eval w)*p) hd).trans ?_
  have hs : (List.finRange (n+1)).toFinset=Finset.univ := by ext i; simp
  rw [hs]
  ring


end FQHEResearch
