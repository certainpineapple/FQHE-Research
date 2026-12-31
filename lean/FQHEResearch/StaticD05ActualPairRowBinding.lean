import FQHEResearch.StaticD05ActualCenterPacket

/-! Link the actual D.2 holomorphic/antiholomorphic readout to the
orthogonal centre packet on the original Gaussian measure. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial Sector
noncomputable section

variable {s : ℕ}

def actualPairRow (p : ℕ) (i j : Fin s) (F : Wave s) (b : Pattern s) : Fin 4 → P s :=
  ![pairCenterRead i j (pairJetDerive p i j (pairGround i j F b)),
    pairCenterRead i j (pairJetDerive p i j (pairPlus i j F b)),
    pairCenterRead i j (pairJetDerive p i j (pairDouble i j F b)),
    pairCenterRead i j (pairAnti i j F b)]

private theorem pair_derive_add (p : ℕ) (i j : Fin s) (f g : P s) :
    pairJetDerive p i j (f+g) = pairJetDerive p i j f+pairJetDerive p i j g := by
  unfold pairJetDerive
  split_ifs <;> simp

private theorem pair_derive_sub (p : ℕ) (i j : Fin s) (f g : P s) :
    pairJetDerive p i j (f-g) = pairJetDerive p i j f-pairJetDerive p i j g := by
  unfold pairJetDerive
  split_ifs <;> simp

private theorem pair_derive_C_mul (p : ℕ) (i j : Fin s) (c : ℂ) (f : P s) :
    pairJetDerive p i j (C c*f) = C c*pairJetDerive p i j f := by
  unfold pairJetDerive
  split_ifs
  · rfl
  simp only [pair_diff_apply,pderiv_C_mul,← mul_sub]

theorem actual_pair_hol_packet {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) (b : Pattern s) (u : Sample s) :
    ((series i j F b (gaussian i u)).coeff (p-1)).coeff 0 =
      guidingCenterPacket i (actualPairRow p i j F b 0)
        (actualPairRow p i j F b 1) (actualPairRow p i j F b 2) u := by
  let V := fun f : P s => pairCenterEval i j (gaussian i u) (pairJetDerive p i j f)
  let w := star (gaussian i u i)
  have hsum : V (leftBar i j F b)+V (rightBar i j F b) =
      V (pairPlus i j F b)-V (pairCommon i j (pairDouble i j F b)) := by
    dsimp only [V]
    rw [← map_add,← pair_derive_add,pair_bar_sum,pair_derive_sub,map_sub]
  have hreg : V (regular i j F b) = V (pairGround i j F b) -
      1/2*V (pairCommon i j (pairPlus i j F b)) +
      1/4*V (pairCommon i j (pairCommon i j (pairDouble i j F b))) := by
    dsimp only [V]
    rw [pair_center_constant,pair_derive_add,pair_derive_sub,
      pair_derive_C_mul,pair_derive_C_mul,map_add,map_sub,map_mul,map_mul]
    simp only [pairCenterEval,eval_C]
  calc
    _ = V (regular i j F b)+w*(V (leftBar i j F b)+V (rightBar i j F b))+
        w*w*V (pairDouble i j F b) := by
      rw [pair_series_hol hp hne]
      dsimp only [V,w,pairDouble]
      ring
    _ = _ := by
      rw [hreg,hsum]
      change _ = guidingCenterPacket i
        (pairCenterRead i j (pairJetDerive p i j (pairGround i j F b)))
        (pairCenterRead i j (pairJetDerive p i j (pairPlus i j F b)))
        (pairCenterRead i j (pairJetDerive p i j (pairDouble i j F b))) u
      rw [actual_center_packet_apply hne]
      simp only [← pair_derive_common] <;> rfl

theorem actual_pair_anti_value {i j : Fin s} (hne : i ≠ j)
    (F : Wave s) (b : Pattern s) (u : Sample s) :
    ((series i j F b (gaussian i u)).coeff 0).coeff 1 =
      guidingValue (actualPairRow 2 i j F b 3) u := by
  rw [pair_series_anti hne,pair_bar_diff]
  change _ = Sector.evaluate u (pairCenterRead i j (pairAnti i j F b))
  exact (pair_center_chart_eval hne u _)

end
end FQHEResearch.StaticD05
