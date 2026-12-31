import FQHEResearch.StaticD04AllOrderRelativeBound
import FQHEResearch.StaticD04AllOrderContactGram
import FQHEResearch.StaticD05ActualInternalRow

/-! Actual all-p internal pair rows: exact separation-axis factors,
vacuum preservation and normalized raising. No p≤2 restriction. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section
variable {s : ℕ}

theorem pairHasse_constant_of_diff_zero {i j : Fin s} (hne : i≠j) {f : P s}
    (hf : pairDiff i j f=0) :
    pairHasse i j f=Polynomial.C f := by
  have h := pairHasse_derivative hne f
  rw [hf,map_zero] at h
  have H := Polynomial.eq_C_of_derivative_eq_zero h
  change pairHasse i j f=Polynomial.C (pairHasseJet i j 0 f) at H
  rwa [pairHasseJet_zero] at H

theorem pairHasseJet_lower_commute {i j : Fin s} (hne : i≠j)
    (v : Axis s) (a : ℕ) (f : P s) :
    pairHasseJet i j a (lower v f)=lower v (pairHasseJet i j a f) := by
  induction a generalizing f with
  | zero => simp only [pairHasseJet_zero]
  | succ a ih =>
    have hc : (a.succ:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
    apply smul_right_injective _ hc
    change (a.succ:ℂ) • pairHasseJet i j a.succ (lower v f)=
      (a.succ:ℂ) • lower v (pairHasseJet i j a.succ f)
    rw [pairHasseJet_succ_smul hne,← map_smul,pairHasseJet_succ_smul hne,
      ← lower_pair_diff_commute,ih]

private theorem all_pair_source_factor {i j : Fin s} {f : P s}
    (hf : pairDiff i j f=0) (G : Wave s) (b : Pattern s) :
    pairGround i j (factorWave f G) b=f*pairGround i j G b ∧
    pairPlus i j (factorWave f G) b=f*pairPlus i j G b ∧
    pairDouble i j (factorWave f G) b=f*pairDouble i j G b ∧
    pairAnti i j (factorWave f G) b=f*pairAnti i j G b := by
  have hm : pairMix i j (factorWave f G) b=f*pairMix i j G b := by
    simp only [pairMix,factorWave,mul_sub]
  have hp : pairPlus i j (factorWave f G) b=f*pairPlus i j G b := by
    simp only [pairPlus,factorWave,mul_add]
  have hd : pairDouble i j (factorWave f G) b=f*pairDouble i j G b := rfl
  have ha : pairAnti i j (factorWave f G) b=f*pairAnti i j G b := by
    simp only [pairAnti,hm,hd,pair_diff_factor hf,mul_add]
  have hg : pairGround i j (factorWave f G) b=f*pairGround i j G b := by
    simp only [pairGround,hm,hd,factorWave,pair_diff_factor hf]
    ring
  exact ⟨hg,hp,hd,ha⟩

theorem all_internal_packet_factor {i j : Fin s} (hne : i≠j) {f : P s}
    (hf : pairDiff i j f=0) (a : ℕ) (G : Wave s) (b : Pattern s) :
    allCenterGround i j a (factorWave f G) b=f*allCenterGround i j a G b ∧
    allCenterPlus i j a (factorWave f G) b=f*allCenterPlus i j a G b ∧
    allCenterDouble i j a (factorWave f G) b=f*allCenterDouble i j a G b ∧
    allCenterAnti i j a (factorWave f G) b=f*allCenterAnti i j a G b := by
  obtain ⟨hg,hp,hd,ha⟩ := all_pair_source_factor hf G b
  have hH := pairHasse_constant_of_diff_zero hne hf
  have hdouble (F : Wave s) : allCenterDouble i j a F b=
      pairHasseJet i j a (pairDouble i j F b) := rfl
  simp only [allCenterGround_relative hne,allCenterPlus_relative hne,hdouble,
    allCenterAnti_relative,hg,hp,hd,ha,pairHasseJet_factor hH]
  exact ⟨trivial,trivial,trivial,trivial⟩

theorem all_internal_jet_factor {i j : Fin s} (hne : i≠j) {v : Axis s}
    (hv : v i=v j) (a c n : ℕ) (G : Wave s) (b : Pattern s) (r : Fin 3) :
    allJetRow i j a c b r (factorWave (normalizedAxisPower v n) G)=
      normalizedAxisPower (pairAxisImage i j v) n * allJetRow i j a c b r G := by
  obtain ⟨hg,hp,hd,ha⟩ := all_internal_packet_factor hne
    (normalized_axis_pair_diff_zero hv n) a G b
  rw [all_jet_row_apply,all_jet_row_apply]
  fin_cases r <;> by_cases h0 : c=0 <;> by_cases h1 : c=1 <;> by_cases h2 : c=2 <;>
    simp [h0,h1,h2,hg,hp,hd,ha,pair_center_read_mul,internal_center_axis_power hne hv,C_mul'] <;> ring

theorem all_internal_packet_vacuum {i j : Fin s} (hne : i≠j) {v : Axis s}
    (a : ℕ) (G : Wave s) (hG : ∀ b,lower v (G b)=0) (b : Pattern s) :
    lower v (allCenterGround i j a G b)=0 ∧ lower v (allCenterPlus i j a G b)=0 ∧
      lower v (allCenterDouble i j a G b)=0 ∧ lower v (allCenterAnti i j a G b)=0 := by
  have hm : lower v (pairMix i j G b)=0 := by simp [pairMix,hG]
  have hp : lower v (pairPlus i j G b)=0 := by simp [pairPlus,hG]
  have hd : lower v (pairDouble i j G b)=0 := hG _
  have ha : lower v (pairAnti i j G b)=0 := by simp [pairAnti,lower_pair_diff_commute,hm,hd]
  have hg : lower v (pairGround i j G b)=0 := by
    simp only [pairGround,C_mul',map_sub,map_smul,lower_pair_diff_commute,
      hG,hm,hd,map_zero,smul_zero,sub_zero]
  have hjet (f : P s) (hf : lower v f=0) : lower v (pairHasseJet i j a f)=0 := by
    rw [← pairHasseJet_lower_commute hne,hf]
    simp [pairHasseJet]
  refine ⟨?_,?_,?_,?_⟩
  · rw [allCenterGround_relative hne]; exact hjet _ hg
  · rw [allCenterPlus_relative hne]; exact hjet _ hp
  · exact hjet _ hd
  · rw [allCenterAnti_relative]; exact hjet _ ha

theorem all_internal_jet_vacuum {i j : Fin s} (hne : i≠j) {v : Axis s}
    (hv : v i=v j) (a c : ℕ) (G : Wave s) (hG : ∀ b,lower v (G b)=0)
    (b : Pattern s) (r : Fin 3) :
    lower (pairAxisImage i j v) (allJetRow i j a c b r G)=0 := by
  obtain ⟨hg,hp,hd,ha⟩ := all_internal_packet_vacuum hne (v:=v) a G hG b
  rw [all_jet_row_apply]
  fin_cases r <;> by_cases h0 : c=0 <;> by_cases h1 : c=1 <;> by_cases h2 : c=2 <;>
    simp [h0,h1,h2,lower_internal_center_read hne hv,hg,hp,hd,ha,show pairCenterRead i j 0=0 by simp [pairCenterRead]]

end
end FQHEResearch.StaticD05
