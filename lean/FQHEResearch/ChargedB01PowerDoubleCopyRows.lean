import FQHEResearch.ChargedB01PowerDoubleCopyLocal
import FQHEResearch.ChargedDoubleCopyRows

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerReverseCollapse_row_other {n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (i j : Fin (n+1)) (hne : j≠i) (b : Fin 2)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedReverseCollapse i (chargedPowerResidueLocalRow κ c₀ W N j b H)=
      chargedPowerResidueLocalRow κ c₀ W N j b (chargedReverseCollapse i H) := by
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
      (chargedPowerResidueLocalRow κ c₀ W N j b H) =
      chargedPowerResidueLocalRow κ c₀ W N j b (MvPolynomial.rename (chargedCollapse x y) H)
  have hpu (p : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) := chargedPartial_rename_outside x y u hux huy p
  have hpv (p : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) := chargedPartial_rename_outside x y v hvx hvy p
  dsimp only [u,v] at hu hv hpu hpv
  by_cases hb : b=0 <;> simp only [chargedPowerResidueLocalRow,hb,if_pos rfl,if_true,if_false,
    chargedPowerClearedMixed,map_add,map_mul,map_neg,MvPolynomial.rename_C,MvPolynomial.rename_X,
    chargedLiftRow_rename,hpu,hpv,hu,hv]
    <;> simp only [←hpu,←hpv,map_mul,map_neg,MvPolynomial.rename_X,hu,hv]

theorem chargedPowerReverseCollapse_rows_other {n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (i : Fin (n+1)) (ε : Fin (n+1)→Fin 2)
    (l : List (Fin (n+1))) (hi : i∉l)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedReverseCollapse i (chargedPowerResidueRows κ c₀ W N ε l H)=
      chargedPowerResidueRows κ c₀ W N ε l (chargedReverseCollapse i H) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hji : j≠i := by intro h; subst j; exact hi (by simp)
    have hi' : i∉l := by intro h; exact hi (by simp [h])
    simp only [chargedPowerResidueRows,chargedPowerReverseCollapse_row_other κ c₀ W N i j hji,ih hi']

theorem chargedPowerClearedRowsApply_append {a n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (u : Fin (n+1)→Fin 2 × Fin a) (l m : List (Fin (n+1)))
    (H : MvPolynomial (Fin (n+1)) ℂ) :
    chargedPowerClearedRowsApply κ c₀ W N u (l++m) H=
      chargedPowerClearedRowsApply κ c₀ W N u l (chargedPowerClearedRowsApply κ c₀ W N u m H) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,chargedPowerClearedRowsApply,ih]

theorem chargedPowerDoubleCopy_rows_bridge {a n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (u : Fin (n+1)→Fin 2 × Fin a) (l : List (Fin (n+1))) (hn : l.Nodup)
    (H : MvPolynomial (Fin (n+1)) ℂ) :
    MvPolynomial.rename (chargedDoubleDiag (n+1))
      (chargedPowerResidueRows κ c₀ W N (fun i=>(u i).1) l
        (chargedCopyPower (fun i=>(u i).2.val) l.toFinset*chargedYCopy H))=
      chargedPowerClearedRowsApply κ c₀ W N u l H := by
  classical
  induction l using List.reverseRecOn generalizing H with
  | nil =>
    simpa [chargedCopyPower,chargedPowerResidueRows,chargedPowerClearedRowsApply] using chargedYCopy_diag H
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
    let P := chargedPowerClearedRow κ c₀ i W N (chargedBasisF (u i)) (chargedBasisG (u i)) H
    have hK : chargedCopyPower k (l++[i]).toFinset=K*(MvPolynomial.X x)^(k i) := by
      unfold chargedCopyPower K
      have he : (l++[i]).toFinset=insert i l.toFinset := by
        ext j
        simp [or_comm]
      rw [he,Finset.prod_insert hi,mul_comm]
      simp only [K,x,chargedCopyPower]
    rw [hK,chargedPowerResidueRows_append,chargedPowerClearedRowsApply_append]
    simp only [chargedPowerResidueRows,chargedPowerClearedRowsApply]
    rw [show K*(MvPolynomial.X x)^(k i)*chargedYCopy H=
      K*((MvPolynomial.X x)^(k i)*chargedYCopy H) by ring]
    rw [chargedPowerResidueLocalRow_mul_independent κ c₀ W N i (u i).1 K _
      (chargedCopyPower_partial_other k _ i hi 0) (chargedCopyPower_partial_other k _ i hi 1)]
    rw [←chargedReverseCollapse_diag i,
      chargedPowerReverseCollapse_rows_other κ c₀ W N i _ l hil]
    let R : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ := chargedPowerResidueLocalRow κ c₀ W N i (u i).1 ((MvPolynomial.X x : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)^k i*chargedYCopy H)
    have hR : chargedReverseCollapse i R=chargedYCopy P := chargedPowerReverseCollapse_basis_row κ c₀ W N i (u i) H
    have hm : chargedReverseCollapse i (@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance K R)=K*chargedYCopy P := by
      calc
        _ = chargedReverseCollapse i K * chargedReverseCollapse i R := map_mul (chargedReverseCollapse i) K R
        _ = _ := by rw [show chargedReverseCollapse i K=K from chargedReverseCollapse_power_other k _ i hi,hR]
    refine (congrArg (fun Q : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ=>MvPolynomial.rename (chargedDoubleDiag (n+1)) (chargedPowerResidueRows κ c₀ W N (fun i=>(u i).1) l Q)) hm).trans ?_
    exact ih hnl P

end FQHEResearch
