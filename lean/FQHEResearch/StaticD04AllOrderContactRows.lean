import FQHEResearch.StaticD04AllOrderPacket
import FQHEResearch.StaticD05ActualContactGram

/-! The complete original contact is a finite Hilbert-space row mass,
complex-linear in one shared lift, for every p. The row labels include
every original Order p and all center oscillator rows. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

private def allGet (i j : Fin s) (b : Pattern s) (a c : Bool) :
    Wave s →ₗ[ℂ] P s := LinearMap.proj (setPair i j b a c)

private def allRegular (i j : Fin s) (b : Pattern s) : Wave s →ₗ[ℂ] P s :=
  allGet i j b false false -
    ((pderiv i).toLinearMap ∘ₗ allGet i j b true false) -
    ((pderiv j).toLinearMap ∘ₗ allGet i j b false true) +
    ((pderiv i).toLinearMap ∘ₗ (pderiv j).toLinearMap ∘ₗ allGet i j b true true)

private def allLeft (i j : Fin s) (b : Pattern s) : Wave s →ₗ[ℂ] P s :=
  allGet i j b true false - ((pderiv j).toLinearMap ∘ₗ allGet i j b true true)

private def allRight (i j : Fin s) (b : Pattern s) : Wave s →ₗ[ℂ] P s :=
  allGet i j b false true - ((pderiv i).toLinearMap ∘ₗ allGet i j b true true)

private def allHasseLinear (i j : Fin s) (a : ℕ) : P s →ₗ[ℂ] P s where
  toFun := pairHasseJet i j a
  map_add' := pairHasseJet_add i j a
  map_smul' c f := by
    change pairHasseJet i j a (c • f)=c • pairHasseJet i j a f
    rw [← C_mul',← C_mul',pairHasseJet_scale]

private def allReadCenter (i j : Fin s) : P s →ₗ[ℂ] P s where
  toFun := pairCenterRead i j
  map_add' _ _ := by simp [pairCenterRead,map_add]
  map_smul' r f := by
    change pairCenterRead i j (r • f) = r • pairCenterRead i j f
    rw [← C_mul',← C_mul']
    simp [pairCenterRead,map_mul,zero_slot_C,pairChart]

private def allD (i j : Fin s) (a : ℕ) (b : Pattern s) : Wave s →ₗ[ℂ] P s :=
  allHasseLinear i j a ∘ₗ allGet i j b true true

private def allG (i j : Fin s) (a : ℕ) (b : Pattern s) : Wave s →ₗ[ℂ] P s :=
  (allHasseLinear i j a ∘ₗ allLeft i j b) +
    (allHasseLinear i j a ∘ₗ allRight i j b) +
    (pairCommon i j ∘ₗ allD i j a b)

private def allF (i j : Fin s) (a : ℕ) (b : Pattern s) : Wave s →ₗ[ℂ] P s :=
  (allHasseLinear i j a ∘ₗ allRegular i j b) +
    (1/2:ℂ) • (pairCommon i j ∘ₗ allG i j a b) -
    (1/4:ℂ) • (pairCommon i j ∘ₗ pairCommon i j ∘ₗ allD i j a b)

private def allA (i j : Fin s) (a : ℕ) (b : Pattern s) : Wave s →ₗ[ℂ] P s :=
  (allHasseLinear i j a ∘ₗ allRight i j b) -
    (allHasseLinear i j a ∘ₗ allLeft i j b)

private theorem allD_apply (i j : Fin s) (a : ℕ) (F : Wave s) (b : Pattern s) :
    allD i j a b F=allCenterDouble i j a F b := rfl

private theorem allG_apply (i j : Fin s) (a : ℕ) (F : Wave s) (b : Pattern s) :
    allG i j a b F=allCenterPlus i j a F b := rfl

private theorem allF_apply (i j : Fin s) (a : ℕ) (F : Wave s) (b : Pattern s) :
    allF i j a b F=allCenterGround i j a F b := by
  simp [allF,allCenterGround,allHasseLinear,allRegular,allGet,regular,allG_apply,allD_apply,C_mul']

private theorem allA_apply (i j : Fin s) (a : ℕ) (F : Wave s) (b : Pattern s) :
    allA i j a b F=allCenterAnti i j a F b := rfl

def allJetRow (i j : Fin s) (a c : ℕ) (b : Pattern s) : Fin 3 → Wave s →ₗ[ℂ] P s :=
  if c=0 then
    ![allReadCenter i j ∘ₗ allF i j a b,
      (pairRoot:ℂ) • (allReadCenter i j ∘ₗ allG i j a b),
      (pairRoot:ℂ) • (allReadCenter i j ∘ₗ allD i j a b)]
  else if c=1 then ![allReadCenter i j ∘ₗ allA i j a b,0,0]
  else if c=2 then ![allReadCenter i j ∘ₗ allD i j a b,0,0]
  else 0

theorem all_jet_row_apply (i j : Fin s) (a c : ℕ) (b : Pattern s) (r : Fin 3) (F : Wave s) :
    allJetRow i j a c b r F =
      if c=0 then ![pairCenterRead i j (allCenterGround i j a F b),
        (pairRoot:ℂ) • pairCenterRead i j (allCenterPlus i j a F b),
        (pairRoot:ℂ) • pairCenterRead i j (allCenterDouble i j a F b)] r
      else if c=1 then ![pairCenterRead i j (allCenterAnti i j a F b),0,0] r
      else if c=2 then ![pairCenterRead i j (allCenterDouble i j a F b),0,0] r
      else 0 := by
  unfold allJetRow
  split_ifs
  · fin_cases r
    · change pairCenterRead i j (allF i j a b F) = _
      rw [allF_apply]
      rfl
    · change (pairRoot:ℂ) • pairCenterRead i j (allG i j a b F) = _
      rw [allG_apply]
      rfl
    · change (pairRoot:ℂ) • pairCenterRead i j (allD i j a b F) = _
      rw [allD_apply]
      rfl
  · fin_cases r <;> rfl
  · fin_cases r <;> rfl
  · rfl

end
end FQHEResearch.StaticD05
