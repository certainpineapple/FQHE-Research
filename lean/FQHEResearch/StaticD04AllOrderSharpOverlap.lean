import FQHEResearch.StaticD04AllOrderInternalAxis
import FQHEResearch.StaticD05ActualInternalRowOverlap

/-! Sharp residual degree M+s for every active actual contact row.
The two pair bits in the spectator pattern are false, saving two
degrees over the earlier generic M+s+2 estimate. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {s : ℕ}

theorem pairHasseJet_grade {i j : Fin s} (hne : i≠j) (a : ℕ)
    {d : ℕ} {f : P s} (hf : f.IsHomogeneous d) :
    (pairHasseJet i j a f).IsHomogeneous (d-a) := by
  induction a generalizing d f with
  | zero => simpa only [pairHasseJet_zero,Nat.sub_zero] using hf
  | succ a ih =>
    have hh := ih (pair_diff_grade i j hf)
    rw [show d-1-a=d-a.succ by omega,← pairHasseJet_succ_smul hne,← C_mul'] at hh
    intro m hm
    have he : coeff m (C (a.succ:ℂ)*pairHasseJet i j a.succ f)≠0 := by
      rw [coeff_C_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)) hm
    exact hh he

theorem bars_active_pair_bound {i j : Fin s} (hne : i≠j)
    (b : Pattern s) (hi : b i=false) (hj : b j=false) :
    bars b+2≤s := by
  have H : bars (setPair i j b true true)≤s := by
    unfold bars
    calc
      _ ≤ ∑ _ : Fin s, (1:ℕ) := Finset.sum_le_sum fun k _=>by split_ifs <;> omega
      _ = s := by simp
  simpa [bars_setPair_from_false hne b hi hj,Nat.add_assoc] using H

def allJetDegree {s : ℕ} (M a c : ℕ) (b : Pattern s) (r : Fin 3) : ℕ :=
  if c=0 then M+bars b+r.val-a
  else if c=1 then M+bars b+1-a
  else if c=2 then M+bars b+2-a
  else 0

theorem all_jet_degree_le {i j : Fin s} (hne : i≠j)
    (M a c : ℕ) (b : Pattern s) (hi : b i=false) (hj : b j=false) (r : Fin 3) :
    allJetDegree M a c b r≤M+s := by
  have hb := bars_active_pair_bound hne b hi hj
  unfold allJetDegree
  split_ifs <;> have := r.isLt <;> omega

private theorem homogeneous_complex_smul {d : ℕ} {f : P s} (hf : f.IsHomogeneous d)
    (c : ℂ) : (c • f).IsHomogeneous d := by
  rw [← C_mul']
  simpa only [zero_add] using (isHomogeneous_C (Fin s) c).mul hf

theorem all_jet_row_grade {i j : Fin s} (hne : i≠j)
    {M : ℕ} {x : P s} {G : Wave s} (hG : G∈Lifts M x)
    (a c : ℕ) (b : Pattern s) (hi : b i=false) (hj : b j=false) (r : Fin 3) :
    (allJetRow i j a c b r G).IsHomogeneous (allJetDegree M a c b r) := by
  let d := M+bars b
  have h00 : (G (setPair i j b false false)).IsHomogeneous d := by
    simpa [d,bars_setPair_from_false hne b hi hj] using (hG.2 (setPair i j b false false)).grade
  have h01 : (G (setPair i j b false true)).IsHomogeneous (d+1) := by
    simpa [d,bars_setPair_from_false hne b hi hj,Nat.add_assoc] using (hG.2 (setPair i j b false true)).grade
  have h10 : (G (setPair i j b true false)).IsHomogeneous (d+1) := by
    simpa [d,bars_setPair_from_false hne b hi hj,Nat.add_assoc] using (hG.2 (setPair i j b true false)).grade
  have h11 : (pairDouble i j G b).IsHomogeneous (d+2) := by
    simpa [pairDouble,d,bars_setPair_from_false hne b hi hj,Nat.add_assoc] using
      (hG.2 (setPair i j b true true)).grade
  have hm : (pairMix i j G b).IsHomogeneous (d+1) := h01.sub h10
  have hp : (pairPlus i j G b).IsHomogeneous (d+1) := h01.add h10
  have hdm : (pairDiff i j (pairMix i j G b)).IsHomogeneous d := by
    simpa using pair_diff_grade i j hm
  have hdd : (pairDiff i j (pairDouble i j G b)).IsHomogeneous (d+1) := by
    simpa [show d+2-1=d+1 by omega] using pair_diff_grade i j h11
  have hddd : (pairDiff i j (pairDiff i j (pairDouble i j G b))).IsHomogeneous d := by
    simpa using pair_diff_grade i j hdd
  have hg : (pairGround i j G b).IsHomogeneous d := by
    have h₁ := (isHomogeneous_C (Fin s) (1/2:ℂ)).mul hdm
    have h₂ := (isHomogeneous_C (Fin s) (1/4:ℂ)).mul hddd
    exact (h00.sub (by simpa only [zero_add] using h₁)).sub (by simpa only [zero_add] using h₂)
  have ha : (pairAnti i j G b).IsHomogeneous (d+1) := hm.add hdd
  have hG0 := pair_center_read_grade i j (pairHasseJet_grade hne a hg)
  have hG1 := pair_center_read_grade i j (pairHasseJet_grade hne a hp)
  have hG2 := pair_center_read_grade i j (pairHasseJet_grade hne a h11)
  have hA := pair_center_read_grade i j (pairHasseJet_grade hne a ha)
  have hD : allCenterDouble i j a G b=pairHasseJet i j a (pairDouble i j G b) := rfl
  rw [all_jet_row_apply]
  by_cases h0 : c=0
  · subst c
    fin_cases r
    · simpa [allJetDegree,allCenterGround_relative hne,d] using hG0
    · simpa [allJetDegree,allCenterPlus_relative hne,d] using homogeneous_complex_smul hG1 (pairRoot:ℂ)
    · simpa [allJetDegree,hD,d] using homogeneous_complex_smul hG2 (pairRoot:ℂ)
  by_cases h1 : c=1
  · subst c
    fin_cases r
    · simpa [allJetDegree,allCenterAnti_relative,d] using hA
    · change (0:P s).IsHomogeneous _
      exact isHomogeneous_zero _ _ _
    · change (0:P s).IsHomogeneous _
      exact isHomogeneous_zero _ _ _
  by_cases h2 : c=2
  · subst c
    fin_cases r
    · simpa [allJetDegree,hD,d] using hG2
    · change (0:P s).IsHomogeneous _
      exact isHomogeneous_zero _ _ _
    · change (0:P s).IsHomogeneous _
      exact isHomogeneous_zero _ _ _
  simp only [if_neg h0,if_neg h1,if_neg h2]
  exact isHomogeneous_zero _ _ _

theorem all_internal_jet_overlap {M n : ℕ} {i j : Fin s}
    (hne : i≠j) (hn : M+s≤n)
    {u v : Axis s} (hu : dot u u=1) (hv : dot v v=1)
    (huint : u i=u j) (hvint : v i=v j) (hρ : |dot u v|≤(2/3:ℝ))
    {f g : P s} {F G : Wave s} (hF : F∈Lifts M f) (hG : G∈Lifts M g)
    (hF₀ : ∀ b,lower u (F b)=0) (hG₀ : ∀ b,lower v (G b)=0)
    (a c : ℕ) (b : Pattern s) (hi : b i=false) (hj : b j=false) (r : Fin 3) :
    ‖⟪allJetRow i j a c b r (factorWave (normalizedAxisPower u n) F),
      allJetRow i j a c b r (factorWave (normalizedAxisPower v n) G)⟫_ℂ‖≤
      eta (2/3:ℝ) (M+s) n *
        (‖allJetRow i j a c b r (factorWave (normalizedAxisPower u n) F)‖*
         ‖allJetRow i j a c b r (factorWave (normalizedAxisPower v n) G)‖) := by
  simp only [all_internal_jet_factor hne huint,all_internal_jet_factor hne hvint]
  exact normalized_axis_overlap
    ((pair_axis_image_dot hne u).trans hu) ((pair_axis_image_dot hne v).trans hv)
    (all_jet_row_grade hne hF a c b hi hj r) (all_jet_row_grade hne hG a c b hi hj r)
    (all_internal_jet_vacuum hne huint a c F hF₀ b r)
    (all_internal_jet_vacuum hne hvint a c G hG₀ b r)
    (by rwa [pair_axis_image_dot_cross hne])
    (all_jet_degree_le hne M a c b hi hj r) hn

end
end FQHEResearch.StaticD05
