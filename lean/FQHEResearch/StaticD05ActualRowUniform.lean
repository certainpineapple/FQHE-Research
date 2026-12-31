import FQHEResearch.StaticD05ActualContactRows
import FQHEResearch.StaticD05PairLowBounds

/-! A coarse but degree-uniform bound for the four actual rows on
relative slot <=4. Constants deliberately need not be sharp. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

def waveFischerMass (F : Wave s) : ℝ := ∑ b, ‖F b‖^2

private theorem wave_mass_nonneg (F : Wave s) : 0 ≤ waveFischerMass F :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem wave_component_norm (F : Wave s) (b : Pattern s) :
    ‖F b‖ ≤ Real.sqrt (waveFischerMass F) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (wave_mass_nonneg F)]
  exact Finset.single_le_sum (fun c _ => sq_nonneg ‖F c‖) (Finset.mem_univ b)

private theorem derive_norm_bound {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) {f : P s} (hf : PairLow i j 4 f) :
    ‖pairJetDerive p i j f‖ ≤ 4*‖f‖ := by
  rcases hp with rfl|rfl
  · simp only [pairJetDerive,if_true]
    linarith [norm_nonneg f]
  · exact pair_low_diff_norm hne le_rfl hf

theorem actual_pair_row_norm_bounds {p : ℕ} {i j : Fin s} (hp : p=1 ∨ p=2)
    (hne : i ≠ j) (F : Wave s) (hF : ∀ b, PairLow i j 4 (F b)) (b : Pattern s) :
    let R := Real.sqrt (waveFischerMass F)
    ‖actualPairRow p i j F b 0‖ ≤ 36*R ∧
    ‖actualPairRow p i j F b 1‖ ≤ 8*R ∧
    ‖actualPairRow p i j F b 2‖ ≤ 4*R ∧
    ‖actualPairRow p i j F b 3‖ ≤ 6*R := by
  let R := Real.sqrt (waveFischerMass F)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hN (c : Pattern s) : ‖F c‖ ≤ R := wave_component_norm F c
  have hm : PairLow i j 4 (pairMix i j F b) := (hF _).sub (hF _)
  have hp' : PairLow i j 4 (pairPlus i j F b) := (hF _).add (hF _)
  have hd : PairLow i j 4 (pairDouble i j F b) := hF _
  have hmN : ‖pairMix i j F b‖ ≤ 2*R := by
    unfold pairMix
    have h₁ := hN (setPair i j b false true)
    have h₂ := hN (setPair i j b true false)
    exact (norm_sub_le _ _).trans (by linarith)
  have hpN : ‖pairPlus i j F b‖ ≤ 2*R := by
    unfold pairPlus
    have h₁ := hN (setPair i j b false true)
    have h₂ := hN (setPair i j b true false)
    exact (norm_add_le _ _).trans (by linarith)
  have hdN : ‖pairDouble i j F b‖ ≤ R := hN _
  have hdm : ‖pairDiff i j (pairMix i j F b)‖ ≤ 8*R :=
    (pair_low_diff_norm hne le_rfl hm).trans (by linarith)
  have hdd : ‖pairDiff i j (pairDouble i j F b)‖ ≤ 4*R :=
    (pair_low_diff_norm hne le_rfl hd).trans (by linarith)
  have hddd : ‖pairDiff i j (pairDiff i j (pairDouble i j F b))‖ ≤ 16*R :=
    (pair_low_diff_norm hne le_rfl (hd.diff hne)).trans (by linarith)
  have hg : PairLow i j 4 (pairGround i j F b) :=
    ((hF _).sub ((hm.diff hne).scale _)).sub (((hd.diff hne).diff hne).scale _)
  have hgN : ‖pairGround i j F b‖ ≤ 9*R := by
    have h₁ : ‖C (1/2:ℂ)*pairDiff i j (pairMix i j F b)‖ ≤ 4*R := by
      rw [C_mul',norm_smul,show ‖(1/2:ℂ)‖ = 1/2 by
        rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast <;> rfl,Complex.norm_real,Real.norm_eq_abs]
        norm_num <;> rfl]
      linarith
    have h₂ : ‖C (1/4:ℂ)*pairDiff i j (pairDiff i j (pairDouble i j F b))‖ ≤ 4*R := by
      rw [C_mul',norm_smul,show ‖(1/4:ℂ)‖ = 1/4 by
        rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by push_cast <;> rfl,Complex.norm_real,Real.norm_eq_abs]
        norm_num <;> rfl]
      linarith
    unfold pairGround
    refine (norm_sub_le _ _).trans ?_
    have h₃ := norm_sub_le (F (setPair i j b false false)) (C (1/2:ℂ)*pairDiff i j (pairMix i j F b))
    linarith [h₃,h₁,h₂,hN (setPair i j b false false)]
  have haN : ‖pairAnti i j F b‖ ≤ 6*R := by
    unfold pairAnti
    exact (norm_add_le _ _).trans (by linarith)
  change _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · change ‖pairCenterRead i j (pairJetDerive p i j (pairGround i j F b))‖ ≤ 36*R
    refine (pair_center_read_norm_le hne _).trans ((derive_norm_bound hp hne hg).trans ?_)
    linarith
  · change ‖pairCenterRead i j (pairJetDerive p i j (pairPlus i j F b))‖ ≤ 8*R
    refine (pair_center_read_norm_le hne _).trans ((derive_norm_bound hp hne hp').trans ?_)
    linarith
  · change ‖pairCenterRead i j (pairJetDerive p i j (pairDouble i j F b))‖ ≤ 4*R
    refine (pair_center_read_norm_le hne _).trans ((derive_norm_bound hp hne hd).trans ?_)
    linarith
  · change ‖pairCenterRead i j (pairAnti i j F b)‖ ≤ 6*R
    exact (pair_center_read_norm_le hne _).trans haN

end
end FQHEResearch.StaticD05
