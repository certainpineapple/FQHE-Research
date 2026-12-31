import FQHEResearch.StaticD05ActualContactRows

/-! The actual four D.2 rows are complex-linear in ONE common lift.
This is the linearity needed for the ten-packet energy Gram sum. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

private def getPair (i j : Fin s) (b : Pattern s) (a c : Bool) :
    Wave s →ₗ[ℂ] P s := LinearMap.proj (setPair i j b a c)

private def readPairCenter (i j : Fin s) : P s →ₗ[ℂ] P s where
  toFun := pairCenterRead i j
  map_add' _ _ := by simp [pairCenterRead,map_add]
  map_smul' r f := by
    change pairCenterRead i j (r • f) = r • pairCenterRead i j f
    rw [← C_mul',← C_mul']
    simp [pairCenterRead,map_mul,zero_slot_C,pairChart]

private def readPairDerive (p : ℕ) (i j : Fin s) : P s →ₗ[ℂ] P s :=
  if p=1 then LinearMap.id else pairDiff i j

private def readPairMix (i j : Fin s) (b : Pattern s) : Wave s →ₗ[ℂ] P s :=
  getPair i j b false true-getPair i j b true false

private def readPairGround (i j : Fin s) (b : Pattern s) : Wave s →ₗ[ℂ] P s :=
  getPair i j b false false -
    (1/2:ℂ) • (pairDiff i j ∘ₗ readPairMix i j b) -
    (1/4:ℂ) • (pairDiff i j ∘ₗ pairDiff i j ∘ₗ getPair i j b true true)

private def readPairHol (p : ℕ) (i j : Fin s) (L : Wave s →ₗ[ℂ] P s) : Wave s →ₗ[ℂ] P s :=
  readPairCenter i j ∘ₗ readPairDerive p i j ∘ₗ L

def actualPairRowLinear (p : ℕ) (i j : Fin s) (b : Pattern s) : Fin 4 → Wave s →ₗ[ℂ] P s :=
  ![readPairHol p i j (readPairGround i j b),
    readPairHol p i j (getPair i j b false true+getPair i j b true false),
    readPairHol p i j (getPair i j b true true),
    readPairCenter i j ∘ₗ (readPairMix i j b+pairDiff i j ∘ₗ getPair i j b true true)]

theorem actual_pair_row_linear_apply (p : ℕ) (i j : Fin s) (F : Wave s)
    (b : Pattern s) (r : Fin 4) :
    actualPairRowLinear p i j b r F = actualPairRow p i j F b r := by
  fin_cases r <;> by_cases hp : p=1 <;>
    simp [actualPairRowLinear,actualPairRow,readPairHol,readPairCenter,readPairDerive,
      readPairMix,readPairGround,getPair,pairGround,pairPlus,pairDouble,pairAnti,pairMix,
      pairJetDerive,hp,C_mul']

theorem actual_pair_row_add (p : ℕ) (i j : Fin s) (F G : Wave s) (b : Pattern s) (r : Fin 4) :
    actualPairRow p i j (F+G) b r =
      actualPairRow p i j F b r+actualPairRow p i j G b r := by
  simp only [← actual_pair_row_linear_apply,map_add]

theorem actual_pair_row_sum {T : Type*} (S : Finset T) (p : ℕ) (i j : Fin s)
    (F : T → Wave s) (b : Pattern s) (r : Fin 4) :
    actualPairRow p i j (∑ t ∈ S,F t) b r =
      ∑ t ∈ S,actualPairRow p i j (F t) b r := by
  simp only [← actual_pair_row_linear_apply,map_sum]

theorem actual_pair_row_smul (p : ℕ) (i j : Fin s) (F : Wave s) (c : ℂ)
    (b : Pattern s) (r : Fin 4) :
    actualPairRow p i j (c • F) b r = c • actualPairRow p i j F b r := by
  simp only [← actual_pair_row_linear_apply,map_smul]

end
end FQHEResearch.StaticD05
