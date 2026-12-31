import FQHEResearch.StaticD04AllOrderTensorGram
import FQHEResearch.StaticD04ChartComplexOccupationGram
import FQHEResearch.StaticD04AllOrderClusterParseval

/-! Exact internal physical energy of an entangled sum in
orthogonal spectator orbitals. This is the actual tensor matrix
formula H_A ⊗ G_B, with all complex cross terms controlled. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section
variable {a b s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem all_weighted_tensor_sum_left (r : Fin a ⊕ Fin b ≃ Fin s)
    {i j : Fin a} (hne : i≠j) (p : ℕ)
    (F : ι → Wave a) (G : ι → Wave b) (u : Pattern a) (w : Pattern b)
    (o : StaticD01.Order p) (t : Fin 3) :
    allWeightedRow p (clusterLeft r i) (clusterLeft r j)
      (clusterPattern r u w,o,t) (∑ q,clusterTensorLift r (F q) (G q)) =
      ∑ q,rename (clusterLeft r) (allWeightedRow p i j (u,o,t) (F q)) *
        rename (clusterRight r) (G q w) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun q _=>all_weighted_tensor_left r hne p _ _ _ _ _ _

theorem tensor_norm_orthogonal_sum (r : Fin a ⊕ Fin b ≃ Fin s)
    (f : ι → P a) (G : ι → Wave b) (g : ι → ℝ)
    (hG : ∀ i j,complexWavePairing (G i) (G j)=if i=j then (g i:ℂ) else 0) :
    (∑ w : Pattern b,‖∑ q,rename (clusterLeft r) (f q) *
      rename (clusterRight r) (G q w)‖^2) =
      ∑ q,g q*‖f q‖^2 := by
  classical
  have hv (w : Pattern b) :
      ‖∑ q,rename (clusterLeft r) (f q)*rename (clusterRight r) (G q w)‖^2 =
      ∑ q,∑ t,(⟪f q,f t⟫_ℂ*⟪G q w,G t w⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜:=ℂ),sum_inner]
    change (∑ i,⟪rename (clusterLeft r) (f i)*rename (clusterRight r) (G i w),
      ∑ q,rename (clusterLeft r) (f q)*rename (clusterRight r) (G q w)⟫_ℂ).re = _
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun q _=>by
      rw [inner_sum,Complex.re_sum]
      exact Finset.sum_congr rfl fun t _=>by rw [Sector.cluster_tensor_inner]
  simp only [hv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _=>?_
  rw [Finset.sum_comm]
  have he (t : ι) : ∑ w : Pattern b,(⟪f q,f t⟫_ℂ*⟪G q w,G t w⟫_ℂ).re =
      (⟪f q,f t⟫_ℂ * complexWavePairing (G q) (G t)).re := by
    simp [complexWavePairing,Finset.mul_sum,Complex.re_sum]
  simp only [he,hG]
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · simp only [if_pos rfl,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    simp only [if_true,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      inner_self_eq_norm_sq_to_K]
    change (((‖f q‖:ℝ):ℂ)^ (2:ℕ)).re * g q = g q*‖f q‖^2
    simp only [pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  · intro t _ ht
    simp [Ne.symm ht]

set_option maxHeartbeats 600000 in
theorem joint_left_exact_matrix (r : Fin a ⊕ Fin b ≃ Fin s)
    {i j : Fin a} (hne : i≠j) (p : ℕ)
    (F : ι → Wave a) (G : ι → Wave b) (g : ι → ℝ)
    (hG : ∀ i j,complexWavePairing (G i) (G j)=if i=j then (g i:ℂ) else 0) :
    contact (clusterLeft r i) (clusterLeft r j) p
      (∑ q,clusterTensorLift r (F q) (G q)) = ∑ q,g q*contact i j p (F q) := by
  have hg : clusterLeft r i≠clusterLeft r j := fun H=>hne (r.injective.comp Sum.inl_injective H)
  rw [all_contact_mass hg]
  unfold Four.mass
  rw [← Equiv.sum_comp (clusterAllRowEquiv p r)]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have he (z : Pattern a × (StaticD01.Order p × Fin 3)) :
      (∑ w : Pattern b,‖allWeightedRow p (clusterLeft r i) (clusterLeft r j)
        (clusterAllRowEquiv p r (w,z)) (∑ q,clusterTensorLift r (F q) (G q))‖^2) =
        ∑ q,g q*‖allWeightedRow p i j z (F q)‖^2 := by
    change (∑ w : Pattern b,‖allWeightedRow p (clusterLeft r i) (clusterLeft r j)
      (clusterPattern r z.1 w,z.2) (∑ q,clusterTensorLift r (F q) (G q))‖^2)=_
    simp only [all_weighted_tensor_sum_left r hne]
    exact tensor_norm_orthogonal_sum r (fun q=>allWeightedRow p i j z (F q)) G g hG
  simp only [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _=>?_
  rw [all_contact_mass hne,Four.mass,Finset.mul_sum]

end
end FQHEResearch.StaticD05.ChartBinding
