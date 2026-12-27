import FQHEResearch.ChargedResidueDiagonalShift
import FQHEResearch.ChargedPairSpecialization

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedResidueHeadSpecialize_C (n : ℕ) (w c : ℂ) :
    chargedResidueHeadSpecialize n w (MvPolynomial.C c)=MvPolynomial.C c := by
  simp [chargedResidueHeadSpecialize]

theorem chargedResidueHeadSpecialize_X_zero (n : ℕ) (w : ℂ) :
    chargedResidueHeadSpecialize n w (MvPolynomial.X (0 : Fin (n+1)))=MvPolynomial.C w := by
  simp [chargedResidueHeadSpecialize]

theorem chargedResidueHeadSpecialize_X_succ (n : ℕ) (w : ℂ) (i : Fin n) :
    chargedResidueHeadSpecialize n w (MvPolynomial.X i.succ)=MvPolynomial.X i := by
  simp [chargedResidueHeadSpecialize]

theorem chargedResidueHeadSpecialize_rename_tail (n : ℕ) (w : ℂ)
    (p : MvPolynomial (Fin n) ℂ) :
    chargedResidueHeadSpecialize n w (MvPolynomial.rename Fin.succ p)=p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [chargedResidueHeadSpecialize_C]
  | add p r hp hr => simp [map_add,hp,hr]
  | mul_X p i hp => simp [map_mul,MvPolynomial.rename_X,hp,chargedResidueHeadSpecialize_X_succ]

theorem chargedResidueHeadSpecialize_delta (n : ℕ) (w : ℂ) :
    chargedResidueHeadSpecialize n w (chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)=
      (∏ i : Fin n,((MvPolynomial.X i : MvPolynomial (Fin n) ℂ)-MvPolynomial.C w))*
        (chargedVandermonde : MvPolynomial (Fin n) ℂ) := by
  classical
  rw [chargedVandermonde_head,map_mul,map_prod,chargedResidueHeadSpecialize_rename_tail]
  simp only [chargedDifference,map_sub,chargedResidueHeadSpecialize_X_zero,
    chargedResidueHeadSpecialize_X_succ]

/-- Pair specialization on first two doubled variables commutes with
embedding original x (or y) coordinates, removing their first variable. -/
theorem chargedDouble_head_embedding (n : ℕ) (w : ℂ) (b : Fin 2)
    (p : MvPolynomial (Fin (n+1)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim n) w
      (MvPolynomial.rename (fun i=>chargedDoubleSlot (n+1) i b) p)=
      MvPolynomial.rename (fun i=>chargedDoubleSlot n i b)
        (chargedResidueHeadSpecialize n w p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.rename_C,chargedResidueHeadSpecialize_C]
    exact chargedPairSpecialize_C (chargedDoubleDim n) w c
  | add p r hp hr => simp [map_add,hp,hr]
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.rename_X,hp]
    congr 1
    refine Fin.cases ?_ ?_ i
    · by_cases h : b=0
      · simp [chargedDoubleSlot,h,chargedPairSpecialize_X_zero,chargedResidueHeadSpecialize_X_zero]
      · simp [chargedDoubleSlot,h,chargedPairSpecialize_X_one,chargedResidueHeadSpecialize_X_zero]
    · intro j
      simp [chargedDoubleSlot,chargedPairSpecialize_X_tail,chargedResidueHeadSpecialize_X_succ]

theorem chargedHeadSpecialize_diag (n : ℕ) (w : ℂ)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedResidueHeadSpecialize n w (MvPolynomial.rename (chargedDoubleDiag (n+1)) H)=
      MvPolynomial.rename (chargedDoubleDiag n) (chargedPairSpecialize (chargedDoubleDim n) w H) := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    simp only [chargedPairSpecialize_C,MvPolynomial.rename_C,chargedResidueHeadSpecialize_C]
    exact (congrArg (chargedResidueHeadSpecialize n w) (MvPolynomial.rename_C (chargedDoubleDiag (n+1)) c)).trans (chargedResidueHeadSpecialize_C n w c)
  | add p r hp hr => simp [map_add,hp,hr]
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.rename_X,hp]
    congr 1
    refine Fin.cases ?_ ?_ i
    · simp [chargedDoubleDiag,chargedResidueHeadSpecialize_X_zero,chargedPairSpecialize_X_zero]
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp only [chargedDoubleDiag,Fin.cases_zero,Fin.cases_succ,chargedResidueHeadSpecialize_X_zero]
        simp [chargedPairSpecialize_X_one]
      · intro k
        simp [chargedDoubleDiag,chargedResidueHeadSpecialize_X_succ,chargedPairSpecialize_X_tail]

theorem chargedResidueInput_add {n : ℕ} (p r : MvPolynomial (Fin n) ℂ) :
    chargedResidueInput (p+r)=chargedResidueInput p+chargedResidueInput r := by
  simp only [chargedResidueInput,mul_add,map_add,add_mul]

theorem chargedResidueInput_headX {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℂ) :
    chargedResidueInput (MvPolynomial.X 0*p)=
      MvPolynomial.X (chargedDoubleSlot (n+1) 0 0)*chargedResidueInput p := by
  simp only [chargedResidueInput,map_mul,MvPolynomial.rename_X,mul_assoc,mul_left_comm,mul_comm]

/-- Cross-list is the actual product indexed by particle labels. -/
theorem chargedCrossList_prod {n : ℕ} (w : ℂ) (l : List (Fin (n+1))) (hn : l.Nodup) :
    chargedCrossList w l=∏ i∈l.toFinset,chargedDoubleCross i w := by
  classical
  induction l with
  | nil => simp [chargedCrossList]
  | cons i l ih =>
    have hi : i∉l.toFinset := by simpa using (List.nodup_cons.mp hn).1
    simp only [chargedCrossList,List.toFinset_cons,Finset.prod_insert hi,ih (List.nodup_cons.mp hn).2]

/-- Exact Jastrow cross product after head specialization of both copies. -/
theorem chargedResidueInput_head_pair {n : ℕ} (w : ℂ)
    (p : MvPolynomial (Fin (n+2)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim (n+1)) w (chargedResidueInput p)=
      @Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance (chargedCrossList w (List.finRange (n+1))) (chargedResidueInput (chargedResidueHeadSpecialize (n+1) w p)) := by
  classical
  simp only [chargedResidueInput,map_mul,map_pow,chargedDouble_head_embedding]
  rw [chargedResidueHeadSpecialize_delta (n+1) w]
  simp only [map_mul,map_prod,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
  rw [chargedCrossList_prod w _ (List.nodup_finRange _)]
  have hs : (List.finRange (n+1)).toFinset=Finset.univ := by ext i; simp
  rw [hs]
  simp only [chargedDoubleCross,Finset.prod_mul_distrib]
  -- The x-copy cross factors have power one, y-copy power two.
  rw [mul_pow,←Finset.prod_pow]
  let fx : Fin (n+1)→Fin (chargedDoubleDim n+1+1) := fun i=>chargedDoubleSlot (n+1) i 0
  let fy : Fin (n+1)→Fin (chargedDoubleDim n+1+1) := fun i=>chargedDoubleSlot (n+1) i 1
  let Xc : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
    ∏ i : Fin (n+1),(MvPolynomial.X (fx i)-MvPolynomial.C w)
  let Yc : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
    ∏ i : Fin (n+1),(MvPolynomial.X (fy i)-MvPolynomial.C w)^2
  let Xd : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
    MvPolynomial.rename fx chargedVandermonde
  let Xr : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
    MvPolynomial.rename fx (chargedResidueHeadSpecialize (n+1) w p)
  let Yd : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
    (MvPolynomial.rename fy chargedVandermonde)^2
  change Xc*Xd*Xr*(Yc*Yd)=(Xc*Yc)*(Xd*Xr*Yd)
  ring

end FQHEResearch
