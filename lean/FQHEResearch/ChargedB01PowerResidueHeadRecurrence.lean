import FQHEResearch.ChargedB01PowerResidueHeadRow
import FQHEResearch.ChargedResidueHeadRecurrence

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerResidueInput_C_mul {n : ℕ} (power : ℕ) (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    chargedPowerResidueInput power (MvPolynomial.C c*p)=MvPolynomial.C c*chargedPowerResidueInput power p := by
  simp only [chargedPowerResidueInput,map_mul,MvPolynomial.rename_C]
  ring

theorem chargedPowerResidueInput_sub {n : ℕ} (power : ℕ) (p r : MvPolynomial (Fin n) ℂ) :
    chargedPowerResidueInput power (p-r)=chargedPowerResidueInput power p-chargedPowerResidueInput power r := by
  apply eq_sub_of_add_eq
  rw [←chargedPowerResidueInput_add,sub_add_cancel]

theorem chargedPowerResidueHead_pole_components {n : ℕ} (power : ℕ) (κ c₀ w : ℂ) (W N : ℂ[X])
    (hW : W.eval w=0)
    (R : (Fin (n+2)→Fin 2)→MvPolynomial (Fin (n+2)) ℂ)
    (ε : Fin (n+1)→Fin 2) :
    let p0 := chargedPowerResidueRows κ c₀ W N (Fin.cons 0 ε) (List.finRange (n+2))
      (chargedPowerResidueInput power (R (Fin.cons 0 ε)))
    let p1 := chargedPowerResidueRows κ c₀ W N (Fin.cons 1 ε) (List.finRange (n+2))
      (chargedPowerResidueInput power (R (Fin.cons 1 ε)))
    chargedPairSpecialize (chargedDoubleDim (n+1)) w p0+
      chargedPairSpecialize (chargedDoubleDim (n+1)) w p1 =
      MvPolynomial.C (N.eval w)*
      chargedPowerResidueRows κ c₀ W N ε (List.finRange (n+1))
        (@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance (chargedPowerCrossList power w (List.finRange (n+1))) (chargedPowerResidueInput power (chargedResidueHeadB R w ε))) := by
  classical
  dsimp only
  rw [List.finRange_succ_eq_map]
  simp only [chargedPowerResidueRows,Fin.cons_zero]
  rw [chargedPowerResidueLocalRow_pole0 κ c₀ w W N hW,chargedPowerResidueLocalRow_pole1 κ c₀ w W N hW,
    chargedPowerResidueRows_tail_specialize,chargedPowerResidueRows_tail_specialize,
    chargedPowerResidueInput_head_pair,chargedPowerResidueInput_head_pair]
  unfold chargedResidueHeadB chargedResidueHeadF
  rw [chargedPowerResidueInput_sub,chargedPowerResidueInput_C_mul]
  let Q := MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ
  let K : Q := chargedPowerCrossList power w (List.finRange (n+1))
  let P0 : Q := chargedPowerResidueInput power (chargedResidueHeadSpecialize (n+1) w (R (Fin.cons 0 ε)))
  let P1 : Q := chargedPowerResidueInput power (chargedResidueHeadSpecialize (n+1) w (R (Fin.cons 1 ε)))
  let f : Q → Q := fun P=>chargedPowerResidueRows κ c₀ W N ε (List.finRange (n+1)) P
  change -(MvPolynomial.C (w*N.eval w) : Q)*f (K*P0)+(MvPolynomial.C (N.eval w) : Q)*f (K*P1) = (MvPolynomial.C (N.eval w) : Q)*f (K*(P1-MvPolynomial.C w*P0))
  have hf (P P' : Q) : f (P-P')=f P-f P' := chargedPowerResidueRows_sub κ c₀ W N ε _ P P'
  have hc (P : Q) : f (MvPolynomial.C w*P)=MvPolynomial.C w*f P := chargedPowerResidueRows_C_mul κ c₀ w W N ε _ P
  rw [mul_sub,show K*(MvPolynomial.C w*P0)=MvPolynomial.C w*(K*P0) by ring,hf,hc,map_mul]
  ring


theorem chargedPowerResidueProjection_head_existing {n : ℕ} (power : ℕ) (hp : 1≤power) (κ c₀ w : ℂ) (W0 N : ℂ[X])
    (R : (Fin (n+2)→Fin 2)→MvPolynomial (Fin (n+2)) ℂ) :
    chargedResidueHeadSpecialize (n+1) w
      (chargedPowerClearedResidueProjection power κ c₀ ((X-C w)*W0) N R) =
      MvPolynomial.C (N.eval w)*
        (∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^(power+1))*
        chargedPowerClearedResidueProjection power κ c₀ ((X-C w)*W0) (N+C ((power:ℂ)-c₀)*W0)
          (chargedResidueHeadB R w) := by
  classical
  have hW : ((X-C w)*W0).eval w=0 := by simp
  unfold chargedPowerClearedResidueProjection
  simp only [map_sum,chargedHeadSpecialize_diag]
  rw [chargedResidueComponent_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ε hε
  rw [←map_add]
  have he := chargedPowerResidueHead_pole_components power κ c₀ w ((X-C w)*W0) N hW R ε
  refine (congrArg (MvPolynomial.rename (chargedDoubleDiag (n+1))) he).trans ?_
  rw [map_mul,MvPolynomial.rename_C]
  have hd := chargedPowerCrossList_diag_existing power hp κ c₀ w W0 N ε (List.finRange (n+1)) (List.nodup_finRange _) (chargedPowerResidueInput power (chargedResidueHeadB R w ε))
  refine (congrArg (fun p : MvPolynomial (Fin (n+1)) ℂ => MvPolynomial.C (N.eval w)*p) hd).trans ?_
  have hs : (List.finRange (n+1)).toFinset=Finset.univ := by ext i; simp
  rw [hs]
  ring


theorem chargedPowerResidueHead_fresh_components {n : ℕ} (power : ℕ) (κ c₀ w : ℂ) (W N : ℂ[X])
    (R : (Fin (n+2)→Fin 2)→MvPolynomial (Fin (n+2)) ℂ)
    (hB : ∀ ε : Fin (n+1)→Fin 2,R (Fin.cons 1 ε)=MvPolynomial.X 0*R (Fin.cons 0 ε))
    (ε : Fin (n+1)→Fin 2) :
    let p0 := chargedPowerResidueRows κ c₀ W N (Fin.cons 0 ε) (List.finRange (n+2))
      (chargedPowerResidueInput power (R (Fin.cons 0 ε)))
    let p1 := chargedPowerResidueRows κ c₀ W N (Fin.cons 1 ε) (List.finRange (n+2))
      (chargedPowerResidueInput power (R (Fin.cons 1 ε)))
    chargedPairSpecialize (chargedDoubleDim (n+1)) w p0+
      chargedPairSpecialize (chargedDoubleDim (n+1)) w p1 =
      MvPolynomial.C (κ*W.eval w)*
      chargedPowerResidueRows κ c₀ W N ε (List.finRange (n+1))
        (@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance (chargedPowerCrossList power w (List.finRange (n+1))) (chargedPowerResidueInput power (chargedResidueHeadF R w ε))) := by
  classical
  dsimp only
  rw [List.finRange_succ_eq_map]
  simp only [chargedPowerResidueRows,Fin.cons_zero]
  rw [hB ε,chargedPowerResidueInput_headX]
  have hx : (chargedDoubleSlot (n+2) 0 0 : Fin (chargedDoubleDim (n+1)+1+1)) = (0 : Fin (chargedDoubleDim (n+1)+1+1)) := rfl
  rw [hx,chargedPowerResidueRows_tail_headX,chargedPowerResidueRows_tail_component κ c₀ W N 1 0]
  rw [←map_add]
  have hc := chargedPowerResidueLocalRow_head_cancel κ c₀ W N (chargedPowerResidueRows κ c₀ W N (Fin.cons 0 ε) ((List.finRange (n+1)).map Fin.succ) (chargedPowerResidueInput power (R (Fin.cons 0 ε))))
  refine (congrArg (chargedPairSpecialize (chargedDoubleDim (n+1)) w) hc).trans ?_
  simp only [map_mul,chargedPairSpecialize_C,chargedDoubleSlot,Fin.cases_zero,if_pos rfl,
    chargedPairSpecialize_lift_zero,chargedPowerResidueRows_tail_specialize,chargedPowerResidueInput_head_pair,
    chargedResidueHeadF,map_mul]

theorem chargedPowerResidueProjection_head_fresh {n : ℕ} (power : ℕ) (hp : 1≤power) (κ c₀ w : ℂ) (W N : ℂ[X])
    (R : (Fin (n+2)→Fin 2)→MvPolynomial (Fin (n+2)) ℂ)
    (hB : ∀ ε : Fin (n+1)→Fin 2,R (Fin.cons 1 ε)=MvPolynomial.X 0*R (Fin.cons 0 ε)) :
    chargedResidueHeadSpecialize (n+1) w (chargedPowerClearedResidueProjection power κ c₀ W N R) =
      MvPolynomial.C (κ*W.eval w)*
        (∏ i : Fin (n+1),((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^power)*
        chargedPowerClearedResidueProjection power κ c₀ ((X-C w)*W) ((X-C w)*N+C ((power:ℂ)-c₀)*W)
          (chargedResidueHeadF R w) := by
  classical
  unfold chargedPowerClearedResidueProjection
  simp only [map_sum,chargedHeadSpecialize_diag]
  rw [chargedResidueComponent_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ε hε
  rw [←map_add]
  have he := chargedPowerResidueHead_fresh_components power κ c₀ w W N R hB ε
  refine (congrArg (MvPolynomial.rename (chargedDoubleDiag (n+1))) he).trans ?_
  rw [map_mul,MvPolynomial.rename_C]
  have hd := chargedPowerCrossList_diag_fresh power hp κ c₀ w W N ε (List.finRange (n+1)) (List.nodup_finRange _) (chargedPowerResidueInput power (chargedResidueHeadF R w ε))
  refine (congrArg (fun p : MvPolynomial (Fin (n+1)) ℂ => MvPolynomial.C (κ*W.eval w)*p) hd).trans ?_
  have hs : (List.finRange (n+1)).toFinset=Finset.univ := by ext i; simp
  rw [hs]
  ring


end FQHEResearch
