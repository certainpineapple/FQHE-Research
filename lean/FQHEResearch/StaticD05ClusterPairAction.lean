import FQHEResearch.StaticD05ClusterTensorLift
import FQHEResearch.StaticD05Contact

/-! Disjoint-cluster relabelling: the pair shift and the cyclotron
derivatives act only on the cluster containing the pair. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD01 MvPolynomial
noncomputable section

variable {a b s : ℕ} (r : Fin a ⊕ Fin b ≃ Fin s)

theorem cluster_left_injective : Function.Injective (clusterLeft r) :=
  r.injective.comp Sum.inl_injective

theorem cluster_right_injective : Function.Injective (clusterRight r) :=
  r.injective.comp Sum.inr_injective

theorem cluster_left_right_ne (i : Fin a) (j : Fin b) :
    clusterLeft r i ≠ clusterRight r j := fun h => Sum.noConfusion (r.injective h)

theorem cluster_pair_pattern_left (i j : Fin a) (w : Pattern s) (u v : Bool) :
    setPair (clusterLeft r i) (clusterLeft r j) w u v ∘ clusterLeft r =
      setPair i j (w ∘ clusterLeft r) u v := by
  funext k
  simp only [Function.comp_apply,setPair,Function.update_apply,
    (cluster_left_injective r).eq_iff]

theorem cluster_pair_pattern_right (i j : Fin a) (w : Pattern s) (u v : Bool) :
    setPair (clusterLeft r i) (clusterLeft r j) w u v ∘ clusterRight r =
      w ∘ clusterRight r := by
  funext k
  simp [Function.comp_apply,setPair,Function.update_apply,
    (cluster_left_right_ne r i k).symm,(cluster_left_right_ne r j k).symm]

theorem cluster_left_deriv_right_zero (i : Fin a) (g : P b) :
    pderiv (clusterLeft r i) (rename (clusterRight r) g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add _ _ ha hb => simp only [map_add,ha,hb,add_zero]
  | mul_X g j hg =>
    rw [map_mul,pderiv_mul,hg,rename_X,
      pderiv_X_of_ne (cluster_left_right_ne r i j).symm,zero_mul,mul_zero,add_zero]

theorem cluster_left_deriv_product (i : Fin a) (f : P a) (g : P b) :
    pderiv (clusterLeft r i) (rename (clusterLeft r) f*rename (clusterRight r) g) =
      rename (clusterLeft r) (pderiv i f)*rename (clusterRight r) g := by
  rw [pderiv_mul,pderiv_rename (cluster_left_injective r),
    cluster_left_deriv_right_zero r,mul_zero,add_zero]

theorem cluster_pair_shift_left (i j : Fin a) (z : Fin s → ℂ) (f : P a) :
    atPair (clusterLeft r i) (clusterLeft r j) z (rename (clusterLeft r) f) =
      atPair i j (z ∘ clusterLeft r) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [atPair]
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | mul_X f k hf =>
    rw [map_mul,map_mul,hf,rename_X,map_mul]
    simp only [atPair,eval₂Hom_X',point,Function.comp_apply,(cluster_left_injective r).eq_iff]

theorem cluster_pair_shift_right (i j : Fin a) (z : Fin s → ℂ) (g : P b) :
    atPair (clusterLeft r i) (clusterLeft r j) z (rename (clusterRight r) g) =
      StaticD01.Plane.c (eval (z ∘ clusterRight r) g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [atPair,StaticD01.Plane.c]
  | add _ _ ha hb => simp only [map_add,ha,hb,StaticD01.Plane.c]
  | mul_X g k hg =>
    rw [map_mul,map_mul,hg,rename_X,map_mul]
    simp [atPair,point,(cluster_left_right_ne r i k).symm,(cluster_left_right_ne r j k).symm,
      StaticD01.Plane.c]

end
end FQHEResearch.StaticD05
