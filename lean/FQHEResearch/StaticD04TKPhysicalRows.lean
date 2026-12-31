import FQHEResearch.StaticD04TKSharpRows

/-! Literal p=2 pair-contact rows in the physical orthonormal chart. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

def relativeRead (i j : Fin s) (n : ℕ) (f : P s) : P s :=
  pairCenterRead i j (diffN i j n f)

theorem relativeRead_succ (i j : Fin s) (n : ℕ) (f : P s) :
    relativeRead i j n (pairDiff i j f)=relativeRead i j (n+1) f := rfl

theorem relativeRead_add (i j : Fin s) (n : ℕ) (f g : P s) :
    relativeRead i j n (f+g)=relativeRead i j n f+relativeRead i j n g := by
  induction n generalizing f g with
  | zero => simp [relativeRead,diffN,pairCenterRead]
  | succ n ih =>
    change relativeRead i j n (pairDiff i j (f+g)) = _
    rw [map_add,ih]
    rfl

theorem relativeRead_sub (i j : Fin s) (n : ℕ) (f g : P s) :
    relativeRead i j n (f-g)=relativeRead i j n f-relativeRead i j n g := by
  induction n generalizing f g with
  | zero => simp [relativeRead,diffN,pairCenterRead]
  | succ n ih =>
    change relativeRead i j n (pairDiff i j (f-g)) = _
    rw [map_sub,ih]
    rfl

theorem relativeRead_smul (i j : Fin s) (n : ℕ) (c : ℂ) (f : P s) :
    relativeRead i j n (c • f)=c • relativeRead i j n f := by
  induction n generalizing f with
  | zero =>
    change pairCenterRead i j (c • f)=c • pairCenterRead i j f
    rw [← C_mul',← C_mul']
    simp [pairCenterRead,map_mul,zero_slot_C,pairChart]
  | succ n ih =>
    change relativeRead i j n (pairDiff i j (c • f))=_
    rw [map_smul,ih]
    rfl

theorem hasse_one_pairDiff {i j : Fin s} (hne : i≠j) (f : P s) :
    pairHasseJet i j 1 f=pairDiff i j f := by
  simpa [pairHasseJet_zero] using pairHasseJet_succ_smul hne 0 f

def tkGroundRow (i j : Fin s) (F : Wave s) (b : Pattern s) : P s :=
  relativeRead i j 1 (F (setPair i j b false false)) -
  (1/2:ℂ) • relativeRead i j 2 (F (setPair i j b false true)) +
  (1/2:ℂ) • relativeRead i j 2 (F (setPair i j b true false)) -
  (1/4:ℂ) • relativeRead i j 3 (F (setPair i j b true true))

def tkPlusRow (i j : Fin s) (F : Wave s) (b : Pattern s) : P s :=
  (pairRoot:ℂ) • relativeRead i j 1 (F (setPair i j b false true)) +
  (pairRoot:ℂ) • relativeRead i j 1 (F (setPair i j b true false))

def tkDoubleRow (i j : Fin s) (F : Wave s) (b : Pattern s) : P s :=
  (pairRoot:ℂ) • relativeRead i j 1 (F (setPair i j b true true))

def tkAntiRow (i j : Fin s) (F : Wave s) (b : Pattern s) : P s :=
  relativeRead i j 0 (F (setPair i j b false true)) -
  relativeRead i j 0 (F (setPair i j b true false)) +
  relativeRead i j 1 (F (setPair i j b true true))

theorem tk_ground_binding {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) :
    pairCenterRead i j (allCenterGround i j 1 F b)=tkGroundRow i j F b := by
  rw [allCenterGround_relative hne,hasse_one_pairDiff hne]
  change relativeRead i j 1 (pairGround i j F b)=_
  unfold pairGround pairMix tkGroundRow
  simp only [C_mul',relativeRead_sub,relativeRead_smul,relativeRead_succ,smul_sub]
  abel

theorem tk_plus_binding {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) :
    (pairRoot:ℂ) • pairCenterRead i j (allCenterPlus i j 1 F b)=tkPlusRow i j F b := by
  rw [allCenterPlus_relative hne,hasse_one_pairDiff hne]
  change (pairRoot:ℂ) • relativeRead i j 1 (pairPlus i j F b)=_
  simp [tkPlusRow,pairPlus,relativeRead_add,smul_add]

theorem tk_double_binding {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) :
    (pairRoot:ℂ) • pairCenterRead i j (allCenterDouble i j 1 F b)=tkDoubleRow i j F b := by
  unfold allCenterDouble
  rw [hasse_one_pairDiff hne]
  rfl

theorem tk_anti_binding (i j : Fin s) (F : Wave s) (b : Pattern s) :
    pairCenterRead i j (allCenterAnti i j 0 F b)=tkAntiRow i j F b := by
  rw [allCenterAnti_relative,pairHasseJet_zero]
  change relativeRead i j 0 (pairAnti i j F b)=_
  unfold tkAntiRow pairAnti pairMix pairDouble
  rw [relativeRead_add,relativeRead_sub,relativeRead_succ]

theorem tk_hol_rows {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) :
    actualJetEnergy i j F b 1 0 =
      ‖tkGroundRow i j F b‖^2+‖tkPlusRow i j F b‖^2+‖tkDoubleRow i j F b‖^2 := by
  rw [all_pair_hol_energy hne,tk_ground_binding hne,← tk_plus_binding hne,← tk_double_binding hne]
  simp only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,pair_root_sq]

theorem tk_anti_rows {i j : Fin s} (hne : i≠j) (F : Wave s) (b : Pattern s) :
    actualJetEnergy i j F b 0 1 = ‖tkAntiRow i j F b‖^2 := by
  rw [all_pair_anti_energy hne,tk_anti_binding]

end
end FQHEResearch.StaticD05
