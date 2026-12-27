import FQHEResearch.ChargedResidueGlobalShift

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedDoubleDiag_collapse {n : ℕ} (i : Fin (n+1)) :
    chargedDoubleDiag (n+1) ∘ chargedCollapse (chargedDoubleSlot (n+1) i 0)
      (chargedDoubleSlot (n+1) i 1)=chargedDoubleDiag (n+1) := by
  funext k
  by_cases h : k=chargedDoubleSlot (n+1) i 1
  · subst k
    simp [Function.comp_def,chargedCollapse,chargedDoubleDiag_slot]
  · simp [Function.comp_def,chargedCollapse,h]

theorem chargedSlotCollapse_diag {n : ℕ} (i : Fin (n+1))
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1)) (chargedSlotCollapse i H)=
      MvPolynomial.rename (chargedDoubleDiag (n+1)) H := by
  let f : Fin (chargedDoubleDim n+1+1)→Fin (chargedDoubleDim n+1+1) := chargedCollapse (chargedDoubleSlot (n+1) i 0) (chargedDoubleSlot (n+1) i 1)
  let g : Fin (chargedDoubleDim n+1+1)→Fin (n+1) := chargedDoubleDiag (n+1)
  change MvPolynomial.rename g (MvPolynomial.rename f H)=MvPolynomial.rename g H
  rw [MvPolynomial.rename_rename]
  have he : g ∘ f=g := chargedDoubleDiag_collapse i
  rw [he]

theorem chargedCollapseRows_diag {n : ℕ} (l : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1)) (chargedCollapseRows l H)=
      MvPolynomial.rename (chargedDoubleDiag (n+1)) H := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedCollapseRows,chargedSlotCollapse_diag,ih]

theorem chargedPowerList_diag {n : ℕ} (w : ℂ) (e : ℕ)
    (l : List (Fin (n+1))) (hn : l.Nodup) :
    MvPolynomial.rename (chargedDoubleDiag (n+1)) (chargedPowerList w e l)=
      ∏ i∈l.toFinset, ((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^e := by
  classical
  induction l with
  | nil => simp [chargedPowerList]
  | cons i l ih =>
    have hi : i∉l.toFinset := by simpa using (List.nodup_cons.mp hn).1
    simp only [chargedPowerList,chargedSlotPower,map_mul,map_pow,map_sub,MvPolynomial.rename_X,
      MvPolynomial.rename_C,chargedDoubleDiag_slot,ih (List.nodup_cons.mp hn).2,
      List.toFinset_cons,Finset.prod_insert hi]
    let g : Fin (chargedDoubleDim n+1+1)→Fin (n+1) := chargedDoubleDiag (n+1)
    have hc : MvPolynomial.rename g (MvPolynomial.C w)=MvPolynomial.C w := MvPolynomial.rename_C g w
    exact congrArg (fun z : MvPolynomial (Fin (n+1)) ℂ=> (MvPolynomial.X i-z)^e * ∏ j∈l.toFinset,((MvPolynomial.X j : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^e) hc

theorem chargedCrossList_diag_shift {n : ℕ} (κ w : ℂ) (e : ℕ)
    (W N W' N' : Polynomial ℂ) (ε : Fin (n+1)→Fin 2)
    (hLocal : ∀ i b (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ),
      chargedSlotCollapse i (chargedResidueLocalRow κ W N i b (chargedDoubleCross i w*H))=
        chargedSlotPower i w e*chargedSlotCollapse i (chargedResidueLocalRow κ W' N' i b H))
    (l : List (Fin (n+1))) (hn : l.Nodup)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1))
      (chargedResidueRows κ W N ε l (chargedCrossList w l*H)) =
      (∏ i∈l.toFinset, ((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^e)*
        MvPolynomial.rename (chargedDoubleDiag (n+1)) (chargedResidueRows κ W' N' ε l H) := by
  have he := congrArg (MvPolynomial.rename (chargedDoubleDiag (n+1)))
    (chargedResidueRows_global_shift κ w e W N W' N' ε hLocal l hn H)
  simpa only [map_mul,chargedCollapseRows_diag,chargedPowerList_diag w e l hn] using he

theorem chargedCrossList_diag_existing {n : ℕ} (κ w : ℂ) (W0 N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1))) (hn : l.Nodup)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1))
      (chargedResidueRows κ ((X-C w)*W0) N ε l (chargedCrossList w l*H)) =
      (∏ i∈l.toFinset, ((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^3)*
        MvPolynomial.rename (chargedDoubleDiag (n+1))
          (chargedResidueRows κ ((X-C w)*W0) (N+C (3/2)*W0) ε l H) := by
  apply chargedCrossList_diag_shift κ w 3 ((X-C w)*W0) N ((X-C w)*W0) (N+C (3/2)*W0) ε
  · intro i b P
    exact chargedResidueLocalRow_shift_existing κ w W0 N i b P
  · exact hn

theorem chargedCrossList_diag_fresh {n : ℕ} (κ w : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1))) (hn : l.Nodup)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1))
      (chargedResidueRows κ W N ε l (chargedCrossList w l*H)) =
      (∏ i∈l.toFinset, ((MvPolynomial.X i : MvPolynomial (Fin (n+1)) ℂ)-MvPolynomial.C w)^2)*
        MvPolynomial.rename (chargedDoubleDiag (n+1))
          (chargedResidueRows κ ((X-C w)*W) ((X-C w)*N+C (3/2)*W) ε l H) := by
  apply chargedCrossList_diag_shift κ w 2 W N ((X-C w)*W) ((X-C w)*N+C (3/2)*W) ε
  · intro i b P
    exact chargedResidueLocalRow_shift_fresh κ w W N i b P
  · exact hn

end FQHEResearch
