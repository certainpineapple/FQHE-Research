import FQHEResearch.StaticD05JointNorthStrictExcited
import FQHEResearch.StaticD05ActualDimerBarePositive

/-! Complementary strictness case: if every excited south spectator
slice is zero, the true south lowest-only local component costs
positive bare contact. Combined with actual attained minimum this
is a genuine uniform local joint gap, not merely pointwise strictness. -/
namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

theorem no_excited_south_wave_zero {p : ℕ} {r : Fin 3 ⊕ Fin 2 ≃ Fin 5}
    {F : actualJointSpace p r}
    (hs : ∀ (v : Index 2) (w : Pattern 2),w≠(fun _=>false)→
      clusterSliceWave r v w F.val.val=0)
    (b : Pattern 5) (hb : b∘clusterRight r≠(fun _=>false)) :
    F.val.val b=0 := by
  apply cluster_right_slice_ext r
  intro v
  have he : clusterPattern r (b∘clusterLeft r) (b∘clusterRight r)=b := by
    apply cluster_pattern_ext r
    · funext i
      exact clusterPattern_left r _ _ i
    · funext j
      exact clusterPattern_right r _ _ j
  have H := congrFun (hs v (b∘clusterRight r) hb) (b∘clusterLeft r)
  change clusterRightSlice r v (F.val.val (clusterPattern r
    (b∘clusterLeft r) (b∘clusterRight r)))=0 at H
  rw [he] at H
  rw [H]
  ext u
  simp only [cluster_right_slice_coeff,coeff_zero]

theorem no_excited_south_local_bare {p : ℕ} {r : Fin 3 ⊕ Fin 2 ≃ Fin 5}
    {F : actualJointSpace p r} (hF : F∈actualJointFixed p r (jointLocalInput p r))
    (hs : ∀ (v : Index 2) (w : Pattern 2),w≠(fun _=>false)→
      clusterSliceWave r v w F.val.val=0) (u : Index 3) :
    clusterSliceWave (flipClusterEquiv r) u (fun _=>false) F.val.val =
      coeff u (normalizedTriple (p-1)) • lowest (normalizedDimer (p-1)) := by
  funext w
  by_cases hw : w=(fun _=>false)
  · subst w
    have H : F.val.val (fun _=>false)=jointLocalInput p r := hF
    have he : jointLocalInput p r=
        rename (clusterLeft (flipClusterEquiv r)) (normalizedDimer (p-1))*
        rename (clusterRight (flipClusterEquiv r)) (normalizedTriple (p-1)) := by
      simp only [jointLocalInput,flip_cluster_left,flip_cluster_right,mul_comm]
    unfold clusterSliceWave
    rw [clusterPattern_false,H,he,cluster_right_slice_product]
    simp [lowest]
  · have hb : clusterPattern (flipClusterEquiv r) w (fun _=>false) ∘ clusterRight r
        ≠(fun _=>false) := by
      have he : clusterPattern (flipClusterEquiv r) w (fun _=>false) ∘ clusterRight r=w := by
        rw [← flip_cluster_left r]
        exact funext (clusterPattern_left _ _ _)
      rw [he]
      exact hw
    change clusterRightSlice (flipClusterEquiv r) u
      (F.val.val (clusterPattern (flipClusterEquiv r) w (fun _=>false)))=_
    rw [no_excited_south_wave_zero hs _ hb]
    ext m
    simp [cluster_right_slice_coeff,lowest,hw]

theorem joint_actual_south_bare_pos {p : ℕ} (hp : p=1 ∨ p=2)
    {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} {F : actualJointSpace p r}
    (hF : F∈actualJointFixed p r (jointLocalInput p r))
    (hs : ∀ (v : Index 2) (w : Pattern 2),w≠(fun _=>false)→
      clusterSliceWave r v w F.val.val=0) :
    0<jointSouthEnergy p r F.val.val := by
  have hn : normalizedTriple (p-1)≠0 := by
    intro h
    have H := normalized_triple_norm (p-1)
    rw [h,norm_zero] at H
    norm_num at H
  obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr
    (by simpa using hn : (normalizedTriple (p-1)).support≠∅)
  apply lt_of_le_of_ne (contact_nonneg _ _ _)
  intro h
  have hz : contact (clusterLeft (flipClusterEquiv r) 0)
      (clusterLeft (flipClusterEquiv r) 1) p F.val.val=0 := by
    simpa only [jointSouthEnergy,flip_cluster_left] using h.symm
  have H := zero_cluster_contact_slice (flipClusterEquiv r) hp (by decide : (0:Fin 2)≠1)
    hz u (fun _=>false)
  rw [no_excited_south_local_bare hF hs u,actual_contact_smul hp (by decide)] at H
  have hpos := mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (mem_support_iff.mp hu)))
    (actual_normalized_dimer_bare_pos hp)
  linarith

theorem joint_actual_pointwise_gap {p : ℕ} (hp : p=1 ∨ p=2)
    {r : Fin 3 ⊕ Fin 2 ≃ Fin 5} {F : actualJointSpace p r}
    (hF : F∈actualJointFixed p r (jointLocalInput p r)) :
    trimer p (3*(p-1)) (normalizedTriple (p-1))<jointActualEnergy p r F := by
  by_cases h : ∃ (v : Index 2) (w : Pattern 2),w≠(fun _=>false) ∧
      clusterSliceWave r v w F.val.val≠0
  · obtain ⟨v,w,hw,hneq⟩ := h
    exact lt_add_of_lt_of_nonneg (joint_actual_north_strict_excited hp hF v w hw hneq)
      (contact_nonneg _ _ _)
  · push_neg at h
    exact lt_add_of_le_of_pos (joint_actual_north_lower hp hF)
      (joint_actual_south_bare_pos hp hF h)

theorem actual_joint_uniform_gap {p : ℕ} (hp : p=1 ∨ p=2)
    (r : Fin 3 ⊕ Fin 2 ≃ Fin 5) :
    ∃ δ:ℝ,0<δ ∧ ∀ F∈actualJointFixed p r (jointLocalInput p r),
      trimer p (3*(p-1)) (normalizedTriple (p-1))+δ≤jointActualEnergy p r F := by
  obtain ⟨G,hG,hmin⟩ := actual_joint_attained hp r (jointLocalInput p r)
    (actual_joint_fixed_nonempty p r)
  let e := trimer p (3*(p-1)) (normalizedTriple (p-1))
  let δ := jointActualEnergy p r G-e
  have hδ : 0<δ := sub_pos.mpr (joint_actual_pointwise_gap hp hG)
  refine ⟨δ,hδ,fun F hF=>?_⟩
  have H := minimum_le (fun F _=>(joint_actual_form hp r).nonneg F) hF
  rw [hmin] at H
  exact (show e+δ=jointActualEnergy p r G by dsimp [δ]; ring).le.trans H

end
end FQHEResearch.StaticD05
