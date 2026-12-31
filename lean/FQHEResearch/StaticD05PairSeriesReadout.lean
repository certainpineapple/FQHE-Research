import FQHEResearch.StaticD05PairShift

/-! Arbitrary-particle pointwise holomorphic and antiholomorphic
D.2 readout for the actual series. The centre excitation
decomposition is subsequently an integral identity. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD01 MvPolynomial
noncomputable section

variable {s : ℕ}

def pairJetDerive (p : ℕ) (i j : Fin s) (f : P s) : P s :=
  if p = 1 then f else pairDiff i j f

theorem pair_shift_jet {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (z : Fin s → ℂ) (f : P s) :
    (atPair i j z f).coeff (p-1) =
      Polynomial.C (pairCenterEval i j z (pairJetDerive p i j f)) := by
  rcases hp with rfl|rfl
  · exact pair_shift_zero i j z f
  · exact pair_shift_one hne z f

theorem pair_series_jet {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) (b : Pattern s) (z : Fin s → ℂ) :
    let V := fun f => Polynomial.C (pairCenterEval i j z (pairJetDerive p i j f))
    let W := Polynomial.C (star (z i))
    (series i j F b z).coeff (p-1) =
      V (regular i j F b) +
      (W-Polynomial.X) * V (leftBar i j F b) +
      (W+Polynomial.X) * V (rightBar i j F b) +
      (W-Polynomial.X)*(W+Polynomial.X)*V (F (setPair i j b true true)) := by
  dsimp only
  unfold series
  simp only [StaticD01.Plane.c,
    ← map_sub (Polynomial.C : Polynomial ℂ →+* Series ℂ),
    ← map_add (Polynomial.C : Polynomial ℂ →+* Series ℂ),
    ← map_mul (Polynomial.C : Polynomial ℂ →+* Series ℂ),
    Polynomial.coeff_add,Polynomial.coeff_C_mul,pair_shift_jet hp hne]

theorem pair_series_hol {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) (b : Pattern s) (z : Fin s → ℂ) :
    let V := fun f => pairCenterEval i j z (pairJetDerive p i j f)
    let w := star (z i)
    ((series i j F b z).coeff (p-1)).coeff 0 =
      V (regular i j F b) +
      w*V (leftBar i j F b) + w*V (rightBar i j F b) +
      w*w*V (F (setPair i j b true true)) := by
  dsimp only
  rw [pair_series_jet hp hne]
  simp [Polynomial.mul_coeff_zero]

theorem pair_series_anti {i j : Fin s} (hne : i ≠ j)
    (F : Wave s) (b : Pattern s) (z : Fin s → ℂ) :
    ((series i j F b z).coeff 0).coeff 1 =
      pairCenterEval i j z (rightBar i j F b-leftBar i j F b) := by
  have h := pair_series_jet (p:=1) (Or.inl rfl) hne F b z
  change ((series i j F b z).coeff (1-1)).coeff 1 = _
  rw [h]
  simp [pairJetDerive,Polynomial.mul_coeff_one,Polynomial.mul_coeff_zero] <;> ring

end
end FQHEResearch.StaticD05
