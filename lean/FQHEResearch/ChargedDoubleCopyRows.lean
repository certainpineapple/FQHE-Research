import FQHEResearch.ChargedDoubleCopyLocalRow
import Mathlib.Data.List.Induction

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedReverseCollapse_row_other {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (i j : Fin (n+1)) (hne : j≠i) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedReverseCollapse i (chargedResidueLocalRow κ W N j b H)=
      chargedResidueLocalRow κ W N j b (chargedReverseCollapse i H) := by
  classical
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let u : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) j 0
  let v : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) j 1
  have hux : u≠x := chargedDoubleSlot_distinct_particle _ j i 0 1 hne
  have huy : u≠y := chargedDoubleSlot_distinct_particle _ j i 0 0 hne
  have hvx : v≠x := chargedDoubleSlot_distinct_particle _ j i 1 1 hne
  have hvy : v≠y := chargedDoubleSlot_distinct_particle _ j i 1 0 hne
  have hu : chargedCollapse x y u=u := if_neg huy
  have hv : chargedCollapse x y v=v := if_neg hvy
  change MvPolynomial.rename (chargedCollapse x y)
      (chargedResidueLocalRow κ W N j b H) =
      chargedResidueLocalRow κ W N j b (MvPolynomial.rename (chargedCollapse x y) H)
  have hpu (p : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) := chargedPartial_rename_outside x y u hux huy p
  have hpv (p : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) := chargedPartial_rename_outside x y v hvx hvy p
  dsimp only [u,v] at hu hv hpu hpv
  by_cases hb : b=0 <;> simp only [chargedResidueLocalRow,hb,if_pos rfl,if_true,if_false,
    chargedClearedMixed,map_add,map_mul,map_neg,MvPolynomial.rename_C,MvPolynomial.rename_X,
    chargedLiftRow_rename,hpu,hpv,hu,hv]
    <;> simp only [←hpu,←hpv,map_mul,map_neg,MvPolynomial.rename_X,hu,hv]

theorem chargedReverseCollapse_rows_other {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (i : Fin (n+1)) (ε : Fin (n+1)→Fin 2)
    (l : List (Fin (n+1))) (hi : i∉l)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedReverseCollapse i (chargedResidueRows κ W N ε l H)=
      chargedResidueRows κ W N ε l (chargedReverseCollapse i H) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hji : j≠i := by intro h; subst j; exact hi (by simp)
    have hi' : i∉l := by intro h; exact hi (by simp [h])
    simp only [chargedResidueRows,chargedReverseCollapse_row_other κ W N i j hji,ih hi']

noncomputable def chargedCopyPower {n : ℕ} (k : Fin (n+1)→ℕ)
    (S : Finset (Fin (n+1))) : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ :=
  ∏ j∈S,(MvPolynomial.X (chargedDoubleSlot (n+1) j 0 : Fin (chargedDoubleDim n+1+1)))^(k j)

theorem chargedCopyPower_partial_other {n : ℕ} (k : Fin (n+1)→ℕ)
    (S : Finset (Fin (n+1))) (i : Fin (n+1)) (hi : i∉S) (b : Fin 2) :
    chargedPartial (chargedDoubleSlot (n+1) i b) (chargedCopyPower k S)=0 := by
  classical
  unfold chargedCopyPower
  induction S using Finset.induction_on with
  | empty => simpa using chargedPartial_C (chargedDoubleSlot (n+1) i b) 1
  | @insert j S hj ih =>
    have hji : j≠i := by intro h; subst j; exact hi (Finset.mem_insert_self _ _)
    have hi' : i∉S := fun h=>hi (Finset.mem_insert_of_mem h)
    have he := chargedDoubleSlot_distinct_particle (n+1) j i 0 b hji
    rw [Finset.prod_insert hj,chargedPartial_mul,chargedPartial_Xpow,if_neg he,ih hi']
    ring

theorem chargedReverseCollapse_power_other {n : ℕ} (k : Fin (n+1)→ℕ)
    (S : Finset (Fin (n+1))) (i : Fin (n+1)) (hi : i∉S) :
    chargedReverseCollapse i (chargedCopyPower k S)=chargedCopyPower k S := by
  classical
  unfold chargedCopyPower
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j≠i := fun h=>hi (h ▸ hj)
  have he := chargedDoubleSlot_distinct_particle (n+1) j i 0 0 hji
  simp [chargedReverseCollapse,chargedCollapse,he]

theorem chargedResidueRows_append {n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l m : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedResidueRows κ W N ε (l++m) H=
      chargedResidueRows κ W N ε l (chargedResidueRows κ W N ε m H) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,chargedResidueRows,ih]

theorem chargedClearedRowsApply_append {a n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (u : Fin (n+1)→Fin 2 × Fin a) (l m : List (Fin (n+1)))
    (H : MvPolynomial (Fin (n+1)) ℂ) :
    chargedClearedRowsApply κ W N u (l++m) H=
      chargedClearedRowsApply κ W N u l (chargedClearedRowsApply κ W N u m H) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,chargedClearedRowsApply,ih]

theorem chargedDoubleCopy_rows_bridge {a n : ℕ} (κ : ℂ) (W N : ℂ[X])
    (u : Fin (n+1)→Fin 2 × Fin a) (l : List (Fin (n+1))) (hn : l.Nodup)
    (H : MvPolynomial (Fin (n+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1))
      (chargedResidueRows κ W N (fun i=>(u i).1) l
        (chargedCopyPower (fun i=>(u i).2.val) l.toFinset*chargedYCopy H))=
      chargedClearedRowsApply κ W N u l H := by
  classical
  induction l using List.reverseRecOn generalizing H with
  | nil =>
    simpa [chargedCopyPower,chargedResidueRows,chargedClearedRowsApply] using chargedYCopy_diag H
  | append_singleton l i ih =>
    have hsplit := List.nodup_append.mp hn
    have hnl : l.Nodup := hsplit.1
    have hil : i∉l := by
      intro hm
      exact hsplit.2.2 hm (by simp)
    have hi : i∉l.toFinset := by simpa using hil
    let k := fun j : Fin (n+1)=>(u j).2.val
    let K := chargedCopyPower k l.toFinset
    let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
    let P := chargedClearedPhysicalRow κ i W N (chargedBasisF (u i)) (chargedBasisG (u i)) H
    have hK : chargedCopyPower k (l++[i]).toFinset=K*(MvPolynomial.X x)^(k i) := by
      unfold chargedCopyPower K
      have he : (l++[i]).toFinset=insert i l.toFinset := by
        ext j
        simp [or_comm]
      rw [he,Finset.prod_insert hi,mul_comm]
      simp only [K,x,chargedCopyPower]
    rw [hK,chargedResidueRows_append,chargedClearedRowsApply_append]
    simp only [chargedResidueRows,chargedClearedRowsApply]
    rw [show K*(MvPolynomial.X x)^(k i)*chargedYCopy H=
      K*((MvPolynomial.X x)^(k i)*chargedYCopy H) by ring]
    rw [chargedResidueLocalRow_mul_independent κ W N i (u i).1 K _
      (chargedCopyPower_partial_other k _ i hi 0) (chargedCopyPower_partial_other k _ i hi 1)]
    rw [←chargedReverseCollapse_diag i,
      chargedReverseCollapse_rows_other κ W N i _ l hil]
    let R : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ := chargedResidueLocalRow κ W N i (u i).1 ((MvPolynomial.X x : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)^k i*chargedYCopy H)
    have hR : chargedReverseCollapse i R=chargedYCopy P := chargedReverseCollapse_basis_row κ W N i (u i) H
    have hm : chargedReverseCollapse i (@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance K R)=K*chargedYCopy P := by
      calc
        _ = chargedReverseCollapse i K * chargedReverseCollapse i R := map_mul (chargedReverseCollapse i) K R
        _ = _ := by rw [show chargedReverseCollapse i K=K from chargedReverseCollapse_power_other k _ i hi,hR]
    refine (congrArg (fun Q : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ=>MvPolynomial.rename (chargedDoubleDiag (n+1)) (chargedResidueRows κ W N (fun i=>(u i).1) l Q)) hm).trans ?_
    exact ih hnl P

end FQHEResearch
