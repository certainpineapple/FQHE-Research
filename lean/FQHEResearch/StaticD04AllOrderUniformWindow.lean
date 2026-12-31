import FQHEResearch.StaticD04AllOrderRelativeBound
import FQHEResearch.StaticD05ActualContactUniform

/-! Degree-uniform bound on the ORIGINAL arbitrary-p pair contact.
Only the relative window L=p+2 is involved. Constants are coarse;
sharp TK bounds need a further exact finite relative-block norm. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s : ℕ}

def allBoundBase (L : ℕ) : ℝ := Real.sqrt (2*(L:ℝ))+2
def allRowBound (p L : ℕ) : ℝ := (allBoundBase L)^p*(allBoundBase L+2)^2

private theorem all_base_ge (L : ℕ) : 2≤allBoundBase L := by
  unfold allBoundBase
  linarith [Real.sqrt_nonneg (2*(L:ℝ))]

private theorem all_row_bound_nonneg (p L : ℕ) : 0≤allRowBound p L := by
  unfold allRowBound allBoundBase
  positivity

private theorem all_wave_component_norm (F : Wave s) (b : Pattern s) :
    ‖F b‖≤Real.sqrt (waveFischerMass F) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  unfold waveFischerMass
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (fun c _ => sq_nonneg ‖F c‖) (Finset.mem_univ b)

private theorem all_diff_bound {i j : Fin s} (hne : i≠j) {L : ℕ} {f : P s}
    (hf : PairLow i j L f) :
    ‖pairDiff i j f‖≤allBoundBase L*‖f‖ :=
  (pair_low_diff_norm_all hne hf).trans
    (mul_le_mul_of_nonneg_right (by unfold allBoundBase; linarith) (norm_nonneg _))

private theorem real_C_norm (d : ℝ) (hd : 0≤d) (f : P s) :
    ‖C (d:ℂ)*f‖=d*‖f‖ := by
  rw [C_mul',norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]

theorem all_jet_source_bounds {i j : Fin s} (hne : i≠j) (L : ℕ)
    (F : Wave s) (hF : ∀ b, PairLow i j L (F b)) (b : Pattern s) :
    let K := allBoundBase L
    let R := Real.sqrt (waveFischerMass F)
    (PairLow i j L (pairGround i j F b) ∧ ‖pairGround i j F b‖≤(K+2)^2*R) ∧
    (PairLow i j L (pairPlus i j F b) ∧ ‖pairPlus i j F b‖≤(K+2)^2*R) ∧
    (PairLow i j L (pairDouble i j F b) ∧ ‖pairDouble i j F b‖≤(K+2)^2*R) ∧
    (PairLow i j L (pairAnti i j F b) ∧ ‖pairAnti i j F b‖≤(K+2)^2*R) := by
  let K := allBoundBase L
  let R := Real.sqrt (waveFischerMass F)
  have hK : 2≤K := all_base_ge L
  have hK0 : 0≤K := by linarith
  have hR : 0≤R := Real.sqrt_nonneg _
  have hN (c : Pattern s) : ‖F c‖≤R := all_wave_component_norm F c
  have hm : PairLow i j L (pairMix i j F b) := (hF _).sub (hF _)
  have hp : PairLow i j L (pairPlus i j F b) := (hF _).add (hF _)
  have hd : PairLow i j L (pairDouble i j F b) := hF _
  have hg : PairLow i j L (pairGround i j F b) :=
    ((hF _).sub ((hm.diff hne).scale _)).sub (((hd.diff hne).diff hne).scale _)
  have ha : PairLow i j L (pairAnti i j F b) := hm.add (hd.diff hne)
  have hmN : ‖pairMix i j F b‖≤2*R := by
    unfold pairMix
    exact (norm_sub_le _ _).trans (by linarith [hN (setPair i j b false true),hN (setPair i j b true false)])
  have hpN : ‖pairPlus i j F b‖≤2*R := by
    unfold pairPlus
    exact (norm_add_le _ _).trans (by linarith [hN (setPair i j b false true),hN (setPair i j b true false)])
  have hdN : ‖pairDouble i j F b‖≤R := hN _
  have hdm : ‖pairDiff i j (pairMix i j F b)‖≤K*(2*R) :=
    (all_diff_bound hne hm).trans (mul_le_mul_of_nonneg_left hmN hK0)
  have hdd : ‖pairDiff i j (pairDouble i j F b)‖≤K*R :=
    (all_diff_bound hne hd).trans (mul_le_mul_of_nonneg_left hdN hK0)
  have hddd : ‖pairDiff i j (pairDiff i j (pairDouble i j F b))‖≤K*(K*R) :=
    (all_diff_bound hne (hd.diff hne)).trans (mul_le_mul_of_nonneg_left hdd hK0)
  have hG : ‖pairGround i j F b‖≤(1+K+K^2/4)*R := by
    have h1 : ‖C (1/2:ℂ)*pairDiff i j (pairMix i j F b)‖≤(1/2:ℝ)*(K*(2*R)) := by
      rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast <;> rfl,real_C_norm _ (by norm_num)]
      exact mul_le_mul_of_nonneg_left hdm (by norm_num)
    have h2 : ‖C (1/4:ℂ)*pairDiff i j (pairDiff i j (pairDouble i j F b))‖≤(1/4:ℝ)*(K*(K*R)) := by
      rw [show (1/4:ℂ)=((1/4:ℝ):ℂ) by push_cast <;> rfl,real_C_norm _ (by norm_num)]
      exact mul_le_mul_of_nonneg_left hddd (by norm_num)
    unfold pairGround
    refine (norm_sub_le _ _).trans ?_
    have he := norm_sub_le (F (setPair i j b false false)) (C (1/2:ℂ)*pairDiff i j (pairMix i j F b))
    linarith [he,h1,h2,hN (setPair i j b false false)]
  have hA : ‖pairAnti i j F b‖≤(2+K)*R := by
    unfold pairAnti
    refine (norm_add_le _ _).trans ?_
    linarith
  refine ⟨⟨hg,hG.trans ?_⟩,⟨hp,hpN.trans ?_⟩,⟨hd,hdN.trans ?_⟩,⟨ha,hA.trans ?_⟩⟩
  · apply mul_le_mul_of_nonneg_right _ hR
    nlinarith
  · exact mul_le_mul_of_nonneg_right (by nlinarith) hR
  · rw [← one_mul R]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hR
  · exact mul_le_mul_of_nonneg_right (by nlinarith) hR

private theorem all_read_hasse_bound {i j : Fin s} (hne : i≠j)
    {L p a : ℕ} (ha : a≤p) {f : P s} (hf : PairLow i j L f)
    {R : ℝ} (hR : 0≤R) (hn : ‖f‖≤(allBoundBase L+2)^2*R) :
    ‖pairCenterRead i j (pairHasseJet i j a f)‖≤allRowBound p L*R := by
  have hK : 1≤allBoundBase L := (by norm_num : (1:ℝ)≤2).trans (all_base_ge L)
  have hpow : (Real.sqrt (2*(L:ℝ)))^a≤(allBoundBase L)^p := by
    refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) (show Real.sqrt (2*(L:ℝ))≤allBoundBase L by unfold allBoundBase; linarith) a).trans ?_
    exact pow_le_pow_right₀ hK ha
  refine (pair_center_read_norm_le hne _).trans ((pair_low_hasse_norm hne a hf).trans ?_)
  unfold allRowBound
  rw [mul_assoc]
  exact mul_le_mul hpow hn (norm_nonneg _) (by positivity)

theorem all_jet_energy_low {i j : Fin s} (hne : i≠j) {L p a c : ℕ} (ha : a≤p)
    (F : Wave s) (hF : ∀ b, PairLow i j L (F b)) (b : Pattern s) :
    actualJetEnergy i j F b a c≤3*(allRowBound p L)^2*waveFischerMass F := by
  let R := Real.sqrt (waveFischerMass F)
  have hm : 0≤waveFischerMass F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hG,hP,hD,hA⟩ := all_jet_source_bounds hne L F hF b
  have H (f : P s) (hf : PairLow i j L f) (hn : ‖f‖≤(allBoundBase L+2)^2*R) :
      ‖pairCenterRead i j (pairHasseJet i j a f)‖^2≤(allRowBound p L)^2*waveFischerMass F := by
    have hh := all_read_hasse_bound hne ha hf (Real.sqrt_nonneg _) hn
    have H := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rwa [mul_pow,Real.sq_sqrt hm] at H
  have h0 := H _ hG.1 hG.2
  have h1 := H _ hP.1 hP.2
  have h2 := H _ hD.1 hD.2
  unfold pairDouble at h2
  have h3 := H _ hA.1 hA.2
  have hn : 0≤(allRowBound p L)^2*waveFischerMass F := mul_nonneg (sq_nonneg _) hm
  by_cases hc0 : c=0
  · subst c
    rw [all_pair_hol_energy hne,allCenterGround_relative hne,allCenterPlus_relative hne,allCenterDouble]
    linarith [h0,h1,h2]
  by_cases hc1 : c=1
  · subst c
    rw [all_pair_anti_energy hne,allCenterAnti_relative]
    linarith
  by_cases hc2 : c=2
  · subst c
    rw [all_pair_double_anti_energy hne,allCenterDouble]
    linarith
  rw [all_pair_high_anti_energy i j a c (by omega) F b]
  positivity

def allPairContactConstant (s p : ℕ) : ℝ :=
  planeWeight p/2 * ((Fintype.card (Pattern s):ℝ)*(Fintype.card (Order p):ℝ)*
    (3*(allRowBound p (p+2))^2))

theorem all_contact_window_bound {i j : Fin s} (hne : i≠j)
    (p : ℕ) (F : Wave s) :
    contact i j p F ≤ allPairContactConstant s p *
      ∑ b, ‖physicalPairWindow i j (p+2) (F b)‖^2 := by
  rw [physical_pair_window_contact hne]
  let G : Wave s := fun b=>physicalPairWindow i j (p+2) (F b)
  change contact i j p G ≤ allPairContactConstant s p * waveFischerMass G
  unfold contact
  have hG (b : Pattern s) : PairLow i j (p+2) (G b) := pair_low_window i j hne _ _
  have hm : 0≤waveFischerMass G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have H : (∑ b : Pattern s,∑ o : Order p,
      if b i=false ∧ b j=false ∧ (o.val.1.val+o.val.2.val+1)%2=p%2 then
        actualJetEnergy i j G b o.val.1.val o.val.2.val else 0) ≤
      ∑ _ : Pattern s,∑ _ : Order p, 3*(allRowBound p (p+2))^2*waveFischerMass G := by
    refine Finset.sum_le_sum fun b _=>Finset.sum_le_sum fun o _=>?_
    split_ifs
    · exact all_jet_energy_low hne (by have := o.val.1.isLt; omega) G hG b
    · positivity
  refine (mul_le_mul_of_nonneg_left H (div_nonneg (planeWeight_pos p).le (by norm_num))).trans_eq ?_
  simp only [allPairContactConstant,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end
end FQHEResearch.StaticD05
