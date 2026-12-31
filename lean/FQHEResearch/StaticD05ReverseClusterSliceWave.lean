import FQHEResearch.StaticD05ReverseClusterSliceCenter
import FQHEResearch.StaticD05ReverseClusterSliceDerivative
import FQHEResearch.StaticD05ClusterPairAction
import FQHEResearch.StaticD05ActualContactWeighted

/-! Exact cyclotron pattern splitting of an arbitrary physical lift,
and actual internal-edge row transport to its local coefficient slice. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD01 MvPolynomial
noncomputable section

variable {a b s : ℕ}

def clusterPattern (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Pattern a) (v : Pattern b) : Pattern s :=
  fun k => Sum.elim u v (r.symm k)

@[simp] theorem clusterPattern_left (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Pattern a) (v : Pattern b) (i : Fin a) :
    clusterPattern r u v (clusterLeft r i)=u i := by
  simp [clusterPattern,clusterLeft,Function.comp_def]

@[simp] theorem clusterPattern_right (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Pattern a) (v : Pattern b) (j : Fin b) :
    clusterPattern r u v (clusterRight r j)=v j := by
  simp [clusterPattern,clusterRight,Function.comp_def]

theorem cluster_pattern_ext (r : Fin a ⊕ Fin b ≃ Fin s)
    {u v : Pattern s} (hL : u ∘ clusterLeft r=v ∘ clusterLeft r)
    (hR : u ∘ clusterRight r=v ∘ clusterRight r) : u=v := by
  funext k
  obtain ⟨l,rfl⟩ := r.surjective k
  cases l with
  | inl i => exact congrFun hL i
  | inr j => exact congrFun hR j

theorem cluster_pattern_setPair_left (r : Fin a ⊕ Fin b ≃ Fin s)
    (i j : Fin a) (u : Pattern a) (v : Pattern b) (c d : Bool) :
    setPair (clusterLeft r i) (clusterLeft r j) (clusterPattern r u v) c d=
      clusterPattern r (setPair i j u c d) v := by
  have hL : clusterPattern r u v ∘ clusterLeft r=u := funext (clusterPattern_left r u v)
  have hR : clusterPattern r u v ∘ clusterRight r=v := funext (clusterPattern_right r u v)
  apply cluster_pattern_ext r
  · rw [cluster_pair_pattern_left,hL]
    funext k
    simp
  · rw [cluster_pair_pattern_right,hR]
    funext k
    simp

def clusterSliceWave (r : Fin a ⊕ Fin b ≃ Fin s) (v : Index b)
    (w : Pattern b) (F : Wave s) : Wave a :=
  fun u => clusterRightSlice r v (F (clusterPattern r u w))

theorem cluster_right_slice_sub (r : Fin a ⊕ Fin b ≃ Fin s) (v : Index b) (f g : P s) :
    clusterRightSlice r v (f-g)=clusterRightSlice r v f-clusterRightSlice r v g := by
  ext u
  simp only [cluster_right_slice_coeff,coeff_sub]

theorem cluster_right_slice_pair_diff (r : Fin a ⊕ Fin b ≃ Fin s)
    (i j : Fin a) (v : Index b) (f : P s) :
    clusterRightSlice r v (pairDiff (clusterLeft r i) (clusterLeft r j) f)=
      pairDiff i j (clusterRightSlice r v f) := by
  simp only [pair_diff_apply,cluster_right_slice_sub,cluster_right_slice_pderiv]

theorem cluster_right_slice_pair_derive (r : Fin a ⊕ Fin b ≃ Fin s)
    (p : ℕ) (i j : Fin a) (v : Index b) (f : P s) :
    clusterRightSlice r v (pairJetDerive p (clusterLeft r i) (clusterLeft r j) f)=
      pairJetDerive p i j (clusterRightSlice r v f) := by
  unfold pairJetDerive
  split_ifs
  · rfl
  · exact cluster_right_slice_pair_diff r i j v f

theorem cluster_right_slice_actual_row (r : Fin a ⊕ Fin b ≃ Fin s)
    {i j : Fin a} (hne : i≠j) (p : ℕ) (v : Index b) (w : Pattern b)
    (F : Wave s) (u : Pattern a) (k : Fin 4) :
    clusterRightSlice r v (actualPairRow p (clusterLeft r i) (clusterLeft r j) F
      (clusterPattern r u w) k)=
    actualPairRow p i j (clusterSliceWave r v w F) u k := by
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
  fin_cases k <;> simp [actualPairRow,cluster_right_slice_center_read r hne,
    cluster_right_slice_pair_derive,hground,hplus,hdouble,hanti]

theorem cluster_right_slice_weighted_row (r : Fin a ⊕ Fin b ≃ Fin s)
    {i j : Fin a} (hne : i≠j) (p : ℕ) (v : Index b) (w : Pattern b)
    (F : Wave s) (u : Pattern a) (k : Fin 4) :
    clusterRightSlice r v (weightedPairRow p (clusterLeft r i) (clusterLeft r j) F
      (clusterPattern r u w,k))=
    weightedPairRow p i j (clusterSliceWave r v w F) (u,k) := by
  unfold weightedPairRow
  simp only [clusterPattern_left]
  split_ifs
  · simp only [C_mul',cluster_right_slice_smul,cluster_right_slice_actual_row r hne]
  · ext t
    simp only [cluster_right_slice_coeff,coeff_zero]

end
end FQHEResearch.StaticD05
