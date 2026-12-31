import FQHEResearch.StaticD05ClusterContact

/-! Actual Fischer norm of a product on two disjoint labelled clusters.
For a normalized lowest-only second cluster its total lift mass is one. -/
namespace FQHEResearch.StaticD05.Sector
open MeasureTheory StaticD03.Plane StaticD01 MvPolynomial
open scoped StaticD04
noncomputable section

variable {a b s : ℕ}

theorem cluster_tensor_size (r : Fin a ⊕ Fin b ≃ Fin s) (f : P a) (g : P b) :
    size (rename (clusterLeft r) f*rename (clusterRight r) g) = size f*size g := by
  unfold size
  simp_rw [map_mul,eval_rename,norm_mul,mul_pow]
  simpa only [Function.comp_def] using
    (sphere_cluster_product r
      (fun u => ‖eval (fun i => Four.sample (u i)) f‖^2)
      (fun u => ‖eval (fun i => Four.sample (u i)) g‖^2))

theorem cluster_tensor_norm (r : Fin a ⊕ Fin b ≃ Fin s) (f : P a) (g : P b) :
    ‖rename (clusterLeft r) f*rename (clusterRight r) g‖ = ‖f‖*‖g‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← gaussian_norm,cluster_tensor_size,gaussian_norm,gaussian_norm,mul_pow]

theorem lowest_wave_mass (f : P b) : waveFischerMass (lowest f) = ‖f‖^2 := by
  unfold waveFischerMass lowest
  simp only [apply_ite norm,apply_ite (fun x : ℝ => x^2),norm_zero,zero_pow (by decide : 2≠0)]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ,if_true]

theorem cluster_left_contact_lowest (r : Fin a ⊕ Fin b ≃ Fin s)
    (i j : Fin a) (p : ℕ) (F : Wave a) {g : P b} (hg : ‖g‖=1) :
    contact (clusterLeft r i) (clusterLeft r j) p (clusterTensorLift r F (lowest g)) =
      contact i j p F := by
  rw [cluster_left_contact,lowest_wave_mass,hg,one_pow,mul_one]

end
end FQHEResearch.StaticD05.Sector
