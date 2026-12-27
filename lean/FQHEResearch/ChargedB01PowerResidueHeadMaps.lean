import FQHEResearch.ChargedB01PowerResidueDiagonal
import FQHEResearch.ChargedResidueHeadMaps

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerResidueInput_add {n : ℕ} (power : ℕ) (p r : MvPolynomial (Fin n) ℂ) :
    chargedPowerResidueInput power (p+r)=chargedPowerResidueInput power p+chargedPowerResidueInput power r := by
  simp only [chargedPowerResidueInput,mul_add,map_add,add_mul]

theorem chargedPowerResidueInput_headX {n : ℕ} (power : ℕ) (p : MvPolynomial (Fin (n+1)) ℂ) :
    chargedPowerResidueInput power (MvPolynomial.X 0*p)=
      MvPolynomial.X (chargedDoubleSlot (n+1) 0 0)*chargedPowerResidueInput power p := by
  simp only [chargedPowerResidueInput,map_mul,MvPolynomial.rename_X,mul_assoc,mul_left_comm,mul_comm]

/-- Cross-list is the actual product indexed by particle labels. -/
theorem chargedPowerCrossList_prod {n : ℕ} (power : ℕ) (w : ℂ) (l : List (Fin (n+1))) (hn : l.Nodup) :
    chargedPowerCrossList power w l=∏ i∈l.toFinset,chargedPowerDoubleCross power i w := by
  classical
  induction l with
  | nil => simp [chargedPowerCrossList]
  | cons i l ih =>
    have hi : i∉l.toFinset := by simpa using (List.nodup_cons.mp hn).1
    simp only [chargedPowerCrossList,List.toFinset_cons,Finset.prod_insert hi,ih (List.nodup_cons.mp hn).2]

/-- Exact Jastrow cross product after head specialization of both copies. -/
theorem chargedPowerResidueInput_head_pair {n : ℕ} (power : ℕ) (w : ℂ)
    (p : MvPolynomial (Fin (n+2)) ℂ) :
    chargedPairSpecialize (chargedDoubleDim (n+1)) w (chargedPowerResidueInput power p)=
      @Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance (chargedPowerCrossList power w (List.finRange (n+1))) (chargedPowerResidueInput power (chargedResidueHeadSpecialize (n+1) w p)) := by
  classical
  simp only [chargedPowerResidueInput,map_mul,map_pow,chargedDouble_head_embedding]
  rw [chargedResidueHeadSpecialize_delta (n+1) w]
  simp only [map_mul,map_prod,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
  rw [chargedPowerCrossList_prod power w _ (List.nodup_finRange _)]
  have hs : (List.finRange (n+1)).toFinset=Finset.univ := by ext i; simp
  rw [hs]
  simp only [chargedPowerDoubleCross,Finset.prod_mul_distrib]
  -- The x-copy cross factors have power one, y-copy power two.
  rw [mul_pow,←Finset.prod_pow]
  let fx : Fin (n+1)→Fin (chargedDoubleDim n+1+1) := fun i=>chargedDoubleSlot (n+1) i 0
  let fy : Fin (n+1)→Fin (chargedDoubleDim n+1+1) := fun i=>chargedDoubleSlot (n+1) i 1
  let Xc : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
    ∏ i : Fin (n+1),(MvPolynomial.X (fx i)-MvPolynomial.C w)
  let Yc : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
    ∏ i : Fin (n+1),(MvPolynomial.X (fy i)-MvPolynomial.C w)^power
  let Xd : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
    MvPolynomial.rename fx chargedVandermonde
  let Xr : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
    MvPolynomial.rename fx (chargedResidueHeadSpecialize (n+1) w p)
  let Yd : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
    (MvPolynomial.rename fy chargedVandermonde)^power
  change Xc*Xd*Xr*(Yc*Yd)=(Xc*Yc)*(Xd*Xr*Yd)
  ring

end FQHEResearch
