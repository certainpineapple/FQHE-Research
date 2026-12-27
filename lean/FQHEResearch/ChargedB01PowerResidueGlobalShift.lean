import FQHEResearch.ChargedB01PowerResidueSlotCommute
import FQHEResearch.ChargedResidueGlobalShift

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedPowerCrossList {n : ℕ} (power : ℕ) (w : ℂ) :
    List (Fin (n+1))→MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ
  | []=>1
  | i::l=>chargedPowerDoubleCross power i w*chargedPowerCrossList power w l

theorem chargedPowerCollapseRows_cross_off {n : ℕ} (power : ℕ) (i : Fin (n+1))
    (l : List (Fin (n+1))) (hi : i∉l) (w : ℂ) :
    chargedCollapseRows l (chargedPowerDoubleCross power i w)=chargedPowerDoubleCross power i w := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hne : i≠j := fun h=>hi (h ▸ List.mem_cons_self)
    have hi' : i∉l := fun h=>hi (List.mem_cons_of_mem _ h)
    simp only [chargedCollapseRows,ih hi',chargedPowerSlotCollapse_cross_other power j i hne]

theorem chargedPowerCollapseRows_row_off {n : ℕ} (κ c₀ : ℂ) (W N : Polynomial ℂ)
    (i : Fin (n+1)) (b : Fin 2) (l : List (Fin (n+1))) (hi : i∉l)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedCollapseRows l (chargedPowerResidueLocalRow κ c₀ W N i b H)=
      chargedPowerResidueLocalRow κ c₀ W N i b (chargedCollapseRows l H) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hne : i≠j := fun h=>hi (h ▸ List.mem_cons_self)
    have hi' : i∉l := fun h=>hi (List.mem_cons_of_mem _ h)
    simp only [chargedCollapseRows,ih hi',chargedPowerSlotCollapse_row_other κ c₀ W N j i hne]

/-- Exact global cross-factor shift. Local hypothesis is the proved
slot-shift-existing/fresh identity, not a physical projection assumption. -/
theorem chargedPowerResidueRows_global_shift {n : ℕ} (power : ℕ) (κ c₀ w : ℂ) (e : ℕ)
    (W N W' N' : Polynomial ℂ) (ε : Fin (n+1)→Fin 2)
    (hLocal : ∀ i b (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ),
      chargedSlotCollapse i (chargedPowerResidueLocalRow κ c₀ W N i b (chargedPowerDoubleCross power i w*H))=
        chargedSlotPower i w e*chargedSlotCollapse i (chargedPowerResidueLocalRow κ c₀ W' N' i b H))
    (l : List (Fin (n+1))) (hn : l.Nodup)
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedCollapseRows l (chargedPowerResidueRows κ c₀ W N ε l (chargedPowerCrossList power w l*H)) =
      chargedPowerList w e l * chargedCollapseRows l (chargedPowerResidueRows κ c₀ W' N' ε l H) := by
  classical
  induction l with
  | nil => simp [chargedCollapseRows,chargedPowerResidueRows,chargedPowerCrossList,chargedPowerList]
  | cons i l ih =>
    have hi := (List.nodup_cons.mp hn).1
    have hl := (List.nodup_cons.mp hn).2
    let K := chargedPowerCrossList power w l*H
    let P := chargedCollapseRows l (chargedPowerResidueRows κ c₀ W' N' ε l H)
    let Cx := chargedPowerDoubleCross power i w
    let D := chargedPowerList w e l
    have hCx : ∀ j∈l,∀ b : Fin 2,chargedPartial (chargedDoubleSlot (n+1) j b) Cx=0 := by
      intro j hj b
      exact chargedPowerCross_partial_other power i j (fun h=>hi (h ▸ hj)) b w
    have hD0 := chargedPowerList_partial_off i 0 w e l hi
    have hD1 := chargedPowerList_partial_off i 1 w e l hi
    change chargedSlotCollapse i (chargedCollapseRows l
      (chargedPowerResidueLocalRow κ c₀ W N i (ε i)
        (chargedPowerResidueRows κ c₀ W N ε l ((Cx*chargedPowerCrossList power w l)*H)))) =
      (chargedSlotPower i w e*D)*chargedSlotCollapse i (chargedCollapseRows l
        (chargedPowerResidueLocalRow κ c₀ W' N' i (ε i) (chargedPowerResidueRows κ c₀ W' N' ε l H)))
    rw [show (Cx*chargedPowerCrossList power w l)*H=Cx*K by dsimp [K]; ring,
      chargedPowerResidueRows_mul_independent κ c₀ W N ε l Cx K hCx,
      chargedPowerCollapseRows_row_off κ c₀ W N i (ε i) l hi]
    have hm : chargedCollapseRows l (@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance Cx (chargedPowerResidueRows κ c₀ W N ε l K)) = chargedCollapseRows l Cx*chargedCollapseRows l (chargedPowerResidueRows κ c₀ W N ε l K) := chargedCollapseRows_mul l Cx (chargedPowerResidueRows κ c₀ W N ε l K)
    rw [hm,chargedPowerCollapseRows_cross_off power i l hi]
    change chargedSlotCollapse i (chargedPowerResidueLocalRow κ c₀ W N i (ε i)
      (Cx*chargedCollapseRows l (chargedPowerResidueRows κ c₀ W N ε l (chargedPowerCrossList power w l*H))))=_
    rw [ih hl]
    change chargedSlotCollapse i (chargedPowerResidueLocalRow κ c₀ W N i (ε i) (Cx*(D*P)))=_
    rw [show Cx*(D*P)=D*(Cx*P) by ring,
      chargedPowerResidueLocalRow_mul_independent κ c₀ W N i (ε i) D _ hD0 hD1]
    have hmD : chargedSlotCollapse i (@Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance D (chargedPowerResidueLocalRow κ c₀ W N i (ε i) (Cx*P))) = chargedSlotCollapse i D*chargedSlotCollapse i (chargedPowerResidueLocalRow κ c₀ W N i (ε i) (Cx*P)) := map_mul (chargedSlotCollapse i) D (chargedPowerResidueLocalRow κ c₀ W N i (ε i) (Cx*P))
    rw [hmD,chargedPowerList_collapse_off i w e l hi,hLocal,
      chargedPowerCollapseRows_row_off κ c₀ W' N' i (ε i) l hi]
    change D*(chargedSlotPower i w e*chargedSlotCollapse i
      (chargedPowerResidueLocalRow κ c₀ W' N' i (ε i) P)) =
      (chargedSlotPower i w e*D)*chargedSlotCollapse i
      (chargedPowerResidueLocalRow κ c₀ W' N' i (ε i) P)
    ring

end FQHEResearch
