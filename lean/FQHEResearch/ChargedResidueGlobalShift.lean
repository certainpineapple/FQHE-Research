import FQHEResearch.ChargedResidueSlotCommutation

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedCollapseRows {n : ℕ} :
    List (Fin (n+1))→MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ→
      MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ
  | [],H=>H
  | i::l,H=>chargedSlotCollapse i (chargedCollapseRows l H)

noncomputable def chargedCrossList {n : ℕ} (w : ℂ) :
    List (Fin (n+1))→MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ
  | []=>1
  | i::l=>chargedDoubleCross i w*chargedCrossList w l

noncomputable def chargedPowerList {n : ℕ} (w : ℂ) (e : ℕ) :
    List (Fin (n+1))→MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ
  | []=>1
  | i::l=>chargedSlotPower i w e*chargedPowerList w e l

theorem chargedCollapseRows_mul {n : ℕ} (l : List (Fin (n+1)))
    (K H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedCollapseRows l (K*H)=chargedCollapseRows l K*chargedCollapseRows l H := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedCollapseRows,ih,map_mul]

theorem chargedCollapseRows_cross_off {n : ℕ} (i : Fin (n+1))
    (l : List (Fin (n+1))) (hi : i∉l) (w : ℂ) :
    chargedCollapseRows l (chargedDoubleCross i w)=chargedDoubleCross i w := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hne : i≠j := fun h=>hi (h ▸ List.mem_cons_self)
    have hi' : i∉l := fun h=>hi (List.mem_cons_of_mem _ h)
    simp only [chargedCollapseRows,ih hi',chargedSlotCollapse_cross_other j i hne]

theorem chargedCollapseRows_row_off {n : ℕ} (κ : ℂ) (W N : Polynomial ℂ)
    (i : Fin (n+1)) (b : Fin 2) (l : List (Fin (n+1))) (hi : i∉l)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedCollapseRows l (chargedResidueLocalRow κ W N i b H)=
      chargedResidueLocalRow κ W N i b (chargedCollapseRows l H) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hne : i≠j := fun h=>hi (h ▸ List.mem_cons_self)
    have hi' : i∉l := fun h=>hi (List.mem_cons_of_mem _ h)
    simp only [chargedCollapseRows,ih hi',chargedSlotCollapse_row_other κ W N j i hne]

theorem chargedResidueRows_mul_independent {n : ℕ} (κ : ℂ) (W N : Polynomial ℂ)
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (K H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)
    (hK : ∀ j∈l,∀ b : Fin 2,chargedPartial (chargedDoubleSlot (n+1) j b) K=0) :
    chargedResidueRows κ W N ε l (K*H)=@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance
      K (chargedResidueRows κ W N ε l H) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hj := hK j List.mem_cons_self
    have hl : ∀ k∈l,∀ b : Fin 2,chargedPartial (chargedDoubleSlot (n+1) k b) K=0 :=
      fun k hk b=>hK k (List.mem_cons_of_mem _ hk) b
    simp only [chargedResidueRows,ih hl]
    exact chargedResidueLocalRow_mul_independent κ W N j (ε j) K (chargedResidueRows κ W N ε l H) (hj 0) (hj 1)

theorem chargedPowerList_partial_off {n : ℕ} (i : Fin (n+1)) (b : Fin 2)
    (w : ℂ) (e : ℕ) (l : List (Fin (n+1))) (hi : i∉l) :
    chargedPartial (chargedDoubleSlot (n+1) i b) (chargedPowerList w e l)=0 := by
  induction l with
  | nil => simpa using chargedPartial_C (chargedDoubleSlot (n+1) i b) 1
  | cons j l ih =>
    have hne : i≠j := fun h=>hi (h ▸ List.mem_cons_self)
    have hi' : i∉l := fun h=>hi (List.mem_cons_of_mem _ h)
    simp only [chargedPowerList,chargedPartial_mul,chargedSlotPower_partial_other j i hne b w e,
      ih hi',zero_mul,mul_zero,add_zero]

theorem chargedPowerList_collapse_off {n : ℕ} (i : Fin (n+1))
    (w : ℂ) (e : ℕ) (l : List (Fin (n+1))) (hi : i∉l) :
    chargedSlotCollapse i (chargedPowerList w e l)=chargedPowerList w e l := by
  induction l with
  | nil => simp [chargedPowerList]
  | cons j l ih =>
    have hne : j≠i := by intro h; subst j; exact hi List.mem_cons_self
    have hi' : i∉l := fun h=>hi (List.mem_cons_of_mem _ h)
    simp only [chargedPowerList,map_mul,chargedSlotCollapse_power_other i j hne w e,ih hi']

/-- Exact global cross-factor shift. Local hypothesis is the proved
slot-shift-existing/fresh identity, not a physical projection assumption. -/
theorem chargedResidueRows_global_shift {n : ℕ} (κ w : ℂ) (e : ℕ)
    (W N W' N' : Polynomial ℂ) (ε : Fin (n+1)→Fin 2)
    (hLocal : ∀ i b (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ),
      chargedSlotCollapse i (chargedResidueLocalRow κ W N i b (chargedDoubleCross i w*H))=
        chargedSlotPower i w e*chargedSlotCollapse i (chargedResidueLocalRow κ W' N' i b H))
    (l : List (Fin (n+1))) (hn : l.Nodup)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedCollapseRows l (chargedResidueRows κ W N ε l (chargedCrossList w l*H)) =
      chargedPowerList w e l * chargedCollapseRows l (chargedResidueRows κ W' N' ε l H) := by
  classical
  induction l with
  | nil => simp [chargedCollapseRows,chargedResidueRows,chargedCrossList,chargedPowerList]
  | cons i l ih =>
    have hi := (List.nodup_cons.mp hn).1
    have hl := (List.nodup_cons.mp hn).2
    let K := chargedCrossList w l*H
    let P := chargedCollapseRows l (chargedResidueRows κ W' N' ε l H)
    let Cx := chargedDoubleCross i w
    let D := chargedPowerList w e l
    have hCx : ∀ j∈l,∀ b : Fin 2,chargedPartial (chargedDoubleSlot (n+1) j b) Cx=0 := by
      intro j hj b
      exact chargedCross_partial_other i j (fun h=>hi (h ▸ hj)) b w
    have hD0 := chargedPowerList_partial_off i 0 w e l hi
    have hD1 := chargedPowerList_partial_off i 1 w e l hi
    change chargedSlotCollapse i (chargedCollapseRows l
      (chargedResidueLocalRow κ W N i (ε i)
        (chargedResidueRows κ W N ε l ((Cx*chargedCrossList w l)*H)))) =
      (chargedSlotPower i w e*D)*chargedSlotCollapse i (chargedCollapseRows l
        (chargedResidueLocalRow κ W' N' i (ε i) (chargedResidueRows κ W' N' ε l H)))
    rw [show (Cx*chargedCrossList w l)*H=Cx*K by dsimp [K]; ring,
      chargedResidueRows_mul_independent κ W N ε l Cx K hCx,
      chargedCollapseRows_row_off κ W N i (ε i) l hi]
    have hm : chargedCollapseRows l (@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance Cx (chargedResidueRows κ W N ε l K)) = chargedCollapseRows l Cx*chargedCollapseRows l (chargedResidueRows κ W N ε l K) := chargedCollapseRows_mul l Cx (chargedResidueRows κ W N ε l K)
    rw [hm,chargedCollapseRows_cross_off i l hi]
    change chargedSlotCollapse i (chargedResidueLocalRow κ W N i (ε i)
      (Cx*chargedCollapseRows l (chargedResidueRows κ W N ε l (chargedCrossList w l*H))))=_
    rw [ih hl]
    change chargedSlotCollapse i (chargedResidueLocalRow κ W N i (ε i) (Cx*(D*P)))=_
    rw [show Cx*(D*P)=D*(Cx*P) by ring,
      chargedResidueLocalRow_mul_independent κ W N i (ε i) D _ hD0 hD1]
    have hmD : chargedSlotCollapse i (@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance D (chargedResidueLocalRow κ W N i (ε i) (Cx*P))) = chargedSlotCollapse i D*chargedSlotCollapse i (chargedResidueLocalRow κ W N i (ε i) (Cx*P)) := map_mul (chargedSlotCollapse i) D (chargedResidueLocalRow κ W N i (ε i) (Cx*P))
    rw [hmD,chargedPowerList_collapse_off i w e l hi,hLocal,
      chargedCollapseRows_row_off κ W' N' i (ε i) l hi]
    change D*(chargedSlotPower i w e*chargedSlotCollapse i
      (chargedResidueLocalRow κ W' N' i (ε i) P)) =
      (chargedSlotPower i w e*D)*chargedSlotCollapse i
      (chargedResidueLocalRow κ W' N' i (ε i) P)
    ring

end FQHEResearch
