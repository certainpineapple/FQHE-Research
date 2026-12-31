import FQHEResearch.StaticD05RelabelPairCovariance
import FQHEResearch.StaticD05ActualContactWeighted

/-! All actual weighted physical rows are covariant under genuine
particle relabelling; the Fischer norm is invariant in every size. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section

variable {s : ℕ}

private theorem relabel_fischer_mass (σ : Equiv.Perm (Fin s)) (m : Index s) :
    mass (Finsupp.mapDomain σ m)=mass m := by
  unfold mass
  simp only [Finsupp.mapDomain_equiv_apply]
  exact Equiv.prod_comp σ.symm (fun i=>(Nat.factorial (m i):ℝ))

theorem relabel_fischer_norm (σ : Equiv.Perm (Fin s)) (f : P s) : ‖rename σ f‖=‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [StaticD04.norm_eq,StaticD04.norm_eq,support_rename_of_injective σ.injective,
    Finset.sum_image (Finsupp.mapDomain_injective σ.injective).injOn]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [relabel_fischer_mass,coeff_rename_mapDomain _ σ.injective]

theorem relabel_actual_pair_row (σ : Equiv.Perm (Fin s)) {i j : Fin s}
    (hne : i≠j) (p : ℕ) (F : Wave s) (b : Pattern s) (k : Fin 4) :
    actualPairRow p (σ i) (σ j) (relabelWave σ F) b k =
      rename σ (actualPairRow p i j F (b∘σ) k) := by
  have hm : pairMix (σ i) (σ j) (relabelWave σ F) b=
      rename σ (pairMix i j F (b∘σ)) := by
    simp only [pairMix,relabelWave,relabel_setPair,map_sub]
  have hp : pairPlus (σ i) (σ j) (relabelWave σ F) b=
      rename σ (pairPlus i j F (b∘σ)) := by
    simp only [pairPlus,relabelWave,relabel_setPair,map_add]
  have hd : pairDouble (σ i) (σ j) (relabelWave σ F) b=
      rename σ (pairDouble i j F (b∘σ)) := by
    simp only [pairDouble,relabelWave,relabel_setPair]
  have ha : pairAnti (σ i) (σ j) (relabelWave σ F) b=
      rename σ (pairAnti i j F (b∘σ)) := by
    simp only [pairAnti,hm,hd,relabel_pair_diff,map_add]
  have hg : pairGround (σ i) (σ j) (relabelWave σ F) b=
      rename σ (pairGround i j F (b∘σ)) := by
    simp only [pairGround,hm,hd,relabelWave,relabel_setPair,relabel_pair_diff,
      map_sub,map_mul,rename_C]
  fin_cases k <;> simp [actualPairRow,relabel_center_read σ hne,relabel_pair_derive,hg,hp,hd,ha]

theorem relabel_weighted_pair_row (σ : Equiv.Perm (Fin s)) {i j : Fin s}
    (hne : i≠j) (p : ℕ) (F : Wave s) (b : Pattern s) (k : Fin 4) :
    weightedPairRow p (σ i) (σ j) (relabelWave σ F) (b,k) =
      rename σ (weightedPairRow p i j F (b∘σ,k)) := by
  simp only [weightedPairRow,Prod.fst,Prod.snd,Function.comp_apply]
  split_ifs
  · rw [relabel_actual_pair_row σ hne,map_mul,rename_C]
  · rw [map_zero]

theorem relabel_contact (σ : Equiv.Perm (Fin s)) {i j : Fin s}
    (hne : i≠j) {p : ℕ} (hp : p=1 ∨ p=2) (F : Wave s) :
    contact (σ i) (σ j) p (relabelWave σ F)=contact i j p F := by
  rw [contact_weighted_mass hp (fun h=>hne (σ.injective h)),contact_weighted_mass hp hne]
  unfold Four.mass
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [relabel_weighted_pair_row σ hne,relabel_fischer_norm]
  let e : Pattern s ≃ Pattern s :=
    {toFun:=fun b=>b∘σ,invFun:=fun b=>b∘σ.symm,
      left_inv:=by intro b; funext i; simp,
      right_inv:=by intro b; funext i; simp}
  exact Equiv.sum_comp e (fun b=>∑ k : Fin 4,‖weightedPairRow p i j F (b,k)‖^2)

end
end FQHEResearch.StaticD05
