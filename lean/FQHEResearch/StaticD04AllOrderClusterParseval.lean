import FQHEResearch.StaticD04AllOrderClusterSlice
import FQHEResearch.StaticD05ReverseClusterParseval

/-! Every internal physical contact is exactly the sum of local
contact energies of its genuine complex spectator coefficient slices.
This identity is valid on every Wave, independently of normalization,
and includes every cyclotron pattern and all four physical rows. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {a b s : ℕ}

def clusterAllRowEquiv (p : ℕ) (r : Fin a ⊕ Fin b ≃ Fin s) :
    Pattern b × (Pattern a × (StaticD01.Order p × Fin 3)) ≃ Pattern s × (StaticD01.Order p × Fin 3) where
  toFun z := (clusterPattern r z.2.1 z.1,z.2.2)
  invFun z := (z.1 ∘ clusterRight r,(z.1 ∘ clusterLeft r,z.2))
  left_inv z := by
    apply Prod.ext
    · funext j
      exact clusterPattern_right r z.2.1 z.1 j
    · apply Prod.ext
      · funext i
        exact clusterPattern_left r z.2.1 z.1 i
      · rfl
  right_inv z := by
    apply Prod.ext
    · apply cluster_pattern_ext r
      · funext i
        exact clusterPattern_left r _ _ i
      · funext j
        exact clusterPattern_right r _ _ j
    · rfl

def allContactRightSupport (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ)
    (i j : Fin a) (F : Wave s) : Finset (Index b) :=
  Finset.univ.biUnion (fun z : Pattern s × (StaticD01.Order p × Fin 3) =>
    clusterRightSupport r (allWeightedRow p (clusterLeft r i) (clusterLeft r j) z F))

theorem all_contact_right_support_subset (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ)
    (i j : Fin a) (F : Wave s) (z : Pattern s × (StaticD01.Order p × Fin 3)) :
    clusterRightSupport r (allWeightedRow p (clusterLeft r i) (clusterLeft r j) z F)
      ⊆ allContactRightSupport r p i j F := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,hv⟩

theorem cluster_left_all_contact_parseval_on (r : Fin a ⊕ Fin b ≃ Fin s)
    {p : ℕ} {i j : Fin a} (hne : i≠j) (F : Wave s)
    (V : Finset (Index b)) (hV : allContactRightSupport r p i j F ⊆ V) :
    contact (clusterLeft r i) (clusterLeft r j) p F =
      ∑ w : Pattern b,∑ v ∈ V,mass v*contact i j p (clusterSliceWave r v w F) := by
  have hinj : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  have hg : clusterLeft r i≠clusterLeft r j := fun he=>hne (hinj he)
  rw [all_contact_mass hg]
  unfold Four.mass
  calc
    _ = ∑ z : Pattern b × (Pattern a × (StaticD01.Order p × Fin 3)),
        ‖allWeightedRow p (clusterLeft r i) (clusterLeft r j) (clusterAllRowEquiv p r z) F‖^2 :=
      (Equiv.sum_comp (clusterAllRowEquiv p r) (fun z => ‖allWeightedRow p
        (clusterLeft r i) (clusterLeft r j) z F‖^2)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      have ht (z : Pattern a × (StaticD01.Order p × Fin 3)) :
          ‖allWeightedRow p (clusterLeft r i) (clusterLeft r j)
            (clusterPattern r z.1 w,z.2) F‖^2 =
          ∑ v ∈ V,mass v*‖allWeightedRow p i j z (clusterSliceWave r v w F)‖^2 := by
        have H := cluster_right_slice_parseval_on r
          (allWeightedRow p (clusterLeft r i) (clusterLeft r j)
            (clusterPattern r z.1 w,z.2) F) _ V (fun _ h=>h)
          ((all_contact_right_support_subset r p i j F _).trans hV)
        simpa only [cluster_right_slice_all_weighted r hne] using H
      change (∑ z : Pattern a × (StaticD01.Order p × Fin 3),
        ‖allWeightedRow p (clusterLeft r i) (clusterLeft r j)
          (clusterPattern r z.1 w,z.2) F‖^2)=_
      simp only [ht]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [all_contact_mass hne,Four.mass,Finset.mul_sum]

theorem cluster_left_all_contact_parseval (r : Fin a ⊕ Fin b ≃ Fin s)
    {p : ℕ} {i j : Fin a} (hne : i≠j) (F : Wave s) :
    contact (clusterLeft r i) (clusterLeft r j) p F =
      ∑ w : Pattern b,∑ v ∈ allContactRightSupport r p i j F,
        mass v*contact i j p (clusterSliceWave r v w F) :=
  cluster_left_all_contact_parseval_on r hne F _ (fun _ h=>h)

end
end FQHEResearch.StaticD05
