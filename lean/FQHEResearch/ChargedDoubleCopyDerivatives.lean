import FQHEResearch.ChargedResidueSlotCommutation
import FQHEResearch.ChargedResidueDiagonalShift

namespace FQHEResearch
open Polynomial
open scoped BigOperators
noncomputable def chargedYCopy {n : ℕ} :
    MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
  MvPolynomial.rename (fun i=>(chargedDoubleSlot (n+1) i 1 : Fin (chargedDoubleDim n+1+1)))
noncomputable def chargedReverseCollapse {n : ℕ} (i : Fin (n+1)) :
    MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
  MvPolynomial.rename (chargedCollapse (chargedDoubleSlot (n+1) i 1)
    (chargedDoubleSlot (n+1) i 0))

theorem chargedPartial_YCopy_x {n : ℕ} (i : Fin (n+1))
    (H : MvPolynomial (Fin (n+1)) ℂ) :
    chargedPartial (chargedDoubleSlot (n+1) i 0) (chargedYCopy H)=0 := by
  classical
  induction H using MvPolynomial.induction_on with
  | C c => simp [chargedYCopy,chargedPartial_C]
  | add p r hp hr => simp only [map_add,chargedPartial_add,hp,hr,zero_add]
  | mul_X p j hp =>
    have hn : chargedDoubleSlot (n+1) j 1≠chargedDoubleSlot (n+1) i 0 := by
      by_cases hij : j=i
      · subst j
        exact Ne.symm (chargedDoubleSlot_xy_ne (n+1) i)
      · exact chargedDoubleSlot_distinct_particle _ j i 1 0 hij
    rw [map_mul,chargedPartial_mul,hp]
    simp [chargedYCopy,chargedPartial_X,hn]

theorem chargedPartial_YCopy_y {n : ℕ} (i : Fin (n+1))
    (H : MvPolynomial (Fin (n+1)) ℂ) :
    chargedPartial (chargedDoubleSlot (n+1) i 1) (chargedYCopy H)=
      chargedYCopy (chargedPartial i H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C c => simp [chargedYCopy,chargedPartial_C]
  | add p r hp hr => simp only [map_add,chargedPartial_add,hp,hr]
  | mul_X p j hp =>
    rw [map_mul,chargedPartial_mul,hp,chargedPartial_mul,map_add,map_mul,map_mul]
    have he : chargedDoubleSlot (n+1) j 1=chargedDoubleSlot (n+1) i 1 ↔ j=i := by
      constructor
      · intro h
        have h' := congrArg (chargedDoubleDiag (n+1)) h
        simpa only [chargedDoubleDiag_slot] using h'
      · intro h
        rw [h]
    by_cases h : j=i <;> simp [chargedYCopy,chargedPartial_X,he,h]

theorem chargedReverseCollapse_YCopy {n : ℕ} (i : Fin (n+1))
    (H : MvPolynomial (Fin (n+1)) ℂ) :
    chargedReverseCollapse i (chargedYCopy H)=chargedYCopy H := by
  unfold chargedReverseCollapse chargedYCopy
  rw [MvPolynomial.rename_rename]
  have he : (chargedCollapse (chargedDoubleSlot (n+1) i 1) (chargedDoubleSlot (n+1) i 0)) ∘ (fun j : Fin (n+1)=>chargedDoubleSlot (n+1) j 1) = (fun j : Fin (n+1)=>chargedDoubleSlot (n+1) j 1) := by
    funext j
    have hn : chargedDoubleSlot (n+1) j 1≠chargedDoubleSlot (n+1) i 0 := by
      by_cases h : j=i
      · subst j
        exact Ne.symm (chargedDoubleSlot_xy_ne _ i)
      · exact chargedDoubleSlot_distinct_particle _ j i 1 0 h
    exact if_neg hn
  rw [he]

theorem chargedReverseCollapse_diag {n : ℕ} (i : Fin (n+1))
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1)) (chargedReverseCollapse i H)=
      MvPolynomial.rename (chargedDoubleDiag (n+1)) H := by
  let f : Fin (chargedDoubleDim n+1+1)→Fin (chargedDoubleDim n+1+1) := chargedCollapse (chargedDoubleSlot (n+1) i 1) (chargedDoubleSlot (n+1) i 0)
  let g : Fin (chargedDoubleDim n+1+1)→Fin (n+1) := chargedDoubleDiag (n+1)
  change MvPolynomial.rename g (MvPolynomial.rename f H)=MvPolynomial.rename g H
  rw [MvPolynomial.rename_rename]
  have he : g ∘ f=g := by
    funext j
    by_cases h : j=chargedDoubleSlot (n+1) i 0
    · subst j; simp [f,g,Function.comp_def,chargedCollapse,chargedDoubleDiag_slot]
    · simp [f,g,Function.comp_def,chargedCollapse,h]
  rw [he]

theorem chargedYCopy_diag {n : ℕ} (H : MvPolynomial (Fin (n+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1)) (chargedYCopy H)=H := by
  let f : Fin (n+1)→Fin (chargedDoubleDim n+1+1) := fun i=>chargedDoubleSlot (n+1) i 1
  let g : Fin (chargedDoubleDim n+1+1)→Fin (n+1) := chargedDoubleDiag (n+1)
  change MvPolynomial.rename g (MvPolynomial.rename f H)=H
  rw [MvPolynomial.rename_rename]
  have he : g ∘ f=id := by
    funext i
    exact chargedDoubleDiag_slot _ i 1
  rw [he,MvPolynomial.rename_id]
  rfl
end FQHEResearch
