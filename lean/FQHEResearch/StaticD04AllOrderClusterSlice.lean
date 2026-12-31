import FQHEResearch.StaticD04AllOrderRelativeBound
import FQHEResearch.StaticD04AllOrderContactGram
import FQHEResearch.StaticD05ReverseClusterSliceWave

/-! All-order physical internal contact row acts only on its local
cluster; every genuine spectator coefficient slice commutes with it.
No p=1,2 restriction and no selected lift ansatz. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
noncomputable section
variable {a b s : ℕ}

theorem cluster_right_slice_hasse (r : Fin a ⊕ Fin b ≃ Fin s)
    {i j : Fin a} (hne : i≠j) (k : ℕ) (v : Index b) (f : P s) :
    clusterRightSlice r v (pairHasseJet (clusterLeft r i) (clusterLeft r j) k f) =
      pairHasseJet i j k (clusterRightSlice r v f) := by
  have hinj : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  have hg : clusterLeft r i≠clusterLeft r j := fun h=>hne (hinj h)
  induction k generalizing f with
  | zero => simp only [pairHasseJet_zero]
  | succ k ih =>
    have hc : (k.succ:ℂ)≠0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    apply smul_right_injective _ hc
    change (k.succ:ℂ) • clusterRightSlice r v
      (pairHasseJet (clusterLeft r i) (clusterLeft r j) k.succ f) = _
    rw [← cluster_right_slice_smul,pairHasseJet_succ_smul hg,ih,
      cluster_right_slice_pair_diff]
    change pairHasseJet i j k (pairDiff i j (clusterRightSlice r v f)) =
      (k.succ:ℂ) • pairHasseJet i j k.succ (clusterRightSlice r v f)
    exact (pairHasseJet_succ_smul hne k (clusterRightSlice r v f)).symm

theorem cluster_right_slice_all_jet_row (r : Fin a ⊕ Fin b ≃ Fin s)
    {i j : Fin a} (hne : i≠j) (k h : ℕ) (v : Index b) (w : Pattern b)
    (F : Wave s) (u : Pattern a) (t : Fin 3) :
    clusterRightSlice r v (allJetRow (clusterLeft r i) (clusterLeft r j) k h
      (clusterPattern r u w) t F) =
      allJetRow i j k h u t (clusterSliceWave r v w F) := by
  have hinj : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  have hg : clusterLeft r i≠clusterLeft r j := fun h=>hne (hinj h)
  have hmix : clusterRightSlice r v (pairMix (clusterLeft r i) (clusterLeft r j) F
      (clusterPattern r u w))=pairMix i j (clusterSliceWave r v w F) u := by
    simp only [pairMix,clusterSliceWave,cluster_right_slice_sub,cluster_pattern_setPair_left]
  have hplus : clusterRightSlice r v (pairPlus (clusterLeft r i) (clusterLeft r j) F
      (clusterPattern r u w))=pairPlus i j (clusterSliceWave r v w F) u := by
    simp only [pairPlus,clusterSliceWave,cluster_right_slice_add,cluster_pattern_setPair_left]
  have hdouble : clusterRightSlice r v (pairDouble (clusterLeft r i) (clusterLeft r j) F
      (clusterPattern r u w))=pairDouble i j (clusterSliceWave r v w F) u := by
    simp only [pairDouble,clusterSliceWave,cluster_pattern_setPair_left]
  have hanti : clusterRightSlice r v (pairAnti (clusterLeft r i) (clusterLeft r j) F
      (clusterPattern r u w))=pairAnti i j (clusterSliceWave r v w F) u := by
    simp only [pairAnti,cluster_right_slice_add,cluster_right_slice_pair_diff,hmix,hdouble]
  have hground : clusterRightSlice r v (pairGround (clusterLeft r i) (clusterLeft r j) F
      (clusterPattern r u w))=pairGround i j (clusterSliceWave r v w F) u := by
    simp only [pairGround,C_mul',cluster_right_slice_sub,cluster_right_slice_smul,
      cluster_right_slice_pair_diff,hmix,hdouble,cluster_pattern_setPair_left,clusterSliceWave]
  have hdbl {m : ℕ} (i j : Fin m) (H : Wave m) (b : Pattern m) :
      allCenterDouble i j k H b=pairHasseJet i j k (pairDouble i j H b) := rfl
  have hz : clusterRightSlice r v (0:P s)=0 := by
    ext m
    simp [cluster_right_slice_coeff]
  rw [all_jet_row_apply,all_jet_row_apply]
  split_ifs
  · fin_cases t
    · change clusterRightSlice r v (pairCenterRead _ _ (allCenterGround _ _ k F _))=_
      rw [cluster_right_slice_center_read r hne,allCenterGround_relative hg,
        cluster_right_slice_hasse r hne,hground]
      rw [allCenterGround_relative hne]
      rfl
    · change clusterRightSlice r v ((pairRoot:ℂ) • pairCenterRead _ _ (allCenterPlus _ _ k F _))=_
      rw [cluster_right_slice_smul,cluster_right_slice_center_read r hne,allCenterPlus_relative hg,
        cluster_right_slice_hasse r hne,hplus]
      rw [allCenterPlus_relative hne]
      rfl
    · change clusterRightSlice r v ((pairRoot:ℂ) • pairCenterRead _ _ (allCenterDouble _ _ k F _))=_
      rw [cluster_right_slice_smul,cluster_right_slice_center_read r hne,hdbl,
        cluster_right_slice_hasse r hne,hdouble]
      rfl
  · fin_cases t
    · change clusterRightSlice r v (pairCenterRead _ _ (allCenterAnti _ _ k F _))=_
      rw [cluster_right_slice_center_read r hne,allCenterAnti_relative,
        cluster_right_slice_hasse r hne,hanti]
      rw [allCenterAnti_relative]
      rfl
    · exact hz
    · exact hz
  · fin_cases t
    · change clusterRightSlice r v (pairCenterRead _ _ (allCenterDouble _ _ k F _))=_
      rw [cluster_right_slice_center_read r hne,hdbl,cluster_right_slice_hasse r hne,hdouble]
      rfl
    · exact hz
    · exact hz
  · exact hz

theorem cluster_right_slice_all_weighted (r : Fin a ⊕ Fin b ≃ Fin s)
    {i j : Fin a} (hne : i≠j) (p : ℕ) (v : Index b) (w : Pattern b)
    (F : Wave s) (u : Pattern a) (o : StaticD01.Order p) (t : Fin 3) :
    clusterRightSlice r v (allWeightedRow p (clusterLeft r i) (clusterLeft r j)
      (clusterPattern r u w,o,t) F) =
      allWeightedRow p i j (u,o,t) (clusterSliceWave r v w F) := by
  unfold allWeightedRow
  simp only [clusterPattern_left]
  split_ifs
  · simp only [LinearMap.smul_apply,cluster_right_slice_smul,
      cluster_right_slice_all_jet_row r hne]
  · ext m
    simp [cluster_right_slice_coeff]

end
end FQHEResearch.StaticD05
