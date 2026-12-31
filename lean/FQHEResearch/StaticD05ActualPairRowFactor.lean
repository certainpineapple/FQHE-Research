import FQHEResearch.StaticD05ActualPairRowLinear
import FQHEResearch.StaticD05PairPowerWindow

/-! For a guiding factor constant in the relative direction of an
internal edge, the actual D.2 rows factor by its centre-chart image. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

theorem pair_diff_factor {i j : Fin s} {f : P s} (hf : pairDiff i j f=0) (g : P s) :
    pairDiff i j (f*g)=f*pairDiff i j g := by
  have h : pderiv j f=pderiv i f := sub_eq_zero.mp hf
  simp only [pair_diff_apply,pderiv_mul,h]
  ring

theorem pair_derive_factor (p : ℕ) {i j : Fin s} {f : P s}
    (hf : pairDiff i j f=0) (g : P s) :
    pairJetDerive p i j (f*g)=f*pairJetDerive p i j g := by
  unfold pairJetDerive
  split_ifs
  · rfl
  · exact pair_diff_factor hf g

theorem pair_center_read_mul (i j : Fin s) (f g : P s) :
    pairCenterRead i j (f*g) = pairCenterRead i j f*pairCenterRead i j g := by
  simp [pairCenterRead,map_mul]

theorem actual_pair_row_factor (p : ℕ) {i j : Fin s} {f : P s}
    (hf : pairDiff i j f=0) (G : Wave s) (b : Pattern s) (r : Fin 4) :
    actualPairRow p i j (factorWave f G) b r =
      pairCenterRead i j f * actualPairRow p i j G b r := by
  have hm : pairMix i j (factorWave f G) b = f*pairMix i j G b := by
    simp only [pairMix,factorWave,mul_sub]
  have hp : pairPlus i j (factorWave f G) b = f*pairPlus i j G b := by
    simp only [pairPlus,factorWave,mul_add]
  have hd : pairDouble i j (factorWave f G) b = f*pairDouble i j G b := rfl
  have ha : pairAnti i j (factorWave f G) b = f*pairAnti i j G b := by
    simp only [pairAnti,hm,hd,pair_diff_factor hf,mul_add]
  have hg : pairGround i j (factorWave f G) b = f*pairGround i j G b := by
    simp only [pairGround,hm,hd,factorWave,pair_diff_factor hf]
    ring
  fin_cases r <;> simp [actualPairRow,hg,hp,hd,ha,pair_derive_factor p hf,pair_center_read_mul]

end
end FQHEResearch.StaticD05
