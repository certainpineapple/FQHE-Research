import FQHEResearch.StaticD04TKBoostAtomNorm
import FQHEResearch.StaticD05FiveFixedDoubleBoost
import FQHEResearch.StaticD04ChartJointNormRadiusBase

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
open scoped StaticD04
noncomputable section
variable {s d a b : ℕ}

theorem tk_boost_lowest_mass {i j : Fin s} (hne : i≠j)
    (f : P s) (hf : f.IsHomogeneous d) :
    waveFischerMass (boost i j 1 (lowest f))≤(1+((d:ℝ)+1)/4)*‖f‖^2 := by
  classical
  let z : Pattern s := fun _=>false
  let u := setPair i j z true false
  let v := setPair i j z false true
  let q := C (multiplier 1)*(X j-X i)*f
  have huz : u≠z := fun h=>by
    have H:=congrFun h i
    simp [u,z,setPair,Function.update_apply,hne,hne.symm] at H
  have hvz : v≠z := fun h=>by
    have H:=congrFun h j
    simp [v,z,setPair,Function.update_apply,hne,hne.symm] at H
  have huv : u≠v := fun h=>by
    have H:=congrFun h i
    simp [u,v,z,setPair,Function.update_apply,hne,hne.symm] at H
  have hreset (c e : Bool) : setPair i j (setPair i j z c e) false false=z := by
    funext k
    by_cases hi : k=i <;> by_cases hj : k=j <;>
      simp [z,setPair,Function.update_apply,hi,hj,hne,hne.symm]
  have hzz : setPair i j z false false=z := by
    funext k
    simp [z,setPair,Function.update_apply]
  have hz : boost i j 1 (lowest f) z=f := by
    simp [boost,tilt,hzz,z,lowest]
  have hu : boost i j 1 (lowest f) u= -q := by
    have hr : setPair i j u false false=z := hreset true false
    have hi : u i=true := by simp [u,setPair,Function.update_apply,hne,hne.symm]
    have hj : u j=false := by simp [u,setPair,Function.update_apply]
    unfold boost
    rw [hr,hi,hj]
    simp [tilt,z,lowest,q]
  have hv : boost i j 1 (lowest f) v=q := by
    have hr : setPair i j v false false=z := hreset false true
    have hi : v i=false := by simp [v,setPair,Function.update_apply,hne,hne.symm]
    have hj : v j=true := by simp [v,setPair,Function.update_apply]
    unfold boost
    rw [hr,hi,hj]
    simp [tilt,z,lowest,q]
  have hout (w : Pattern s) (hw : w∉({z,u,v}:Finset (Pattern s))) :
      boost i j 1 (lowest f) w=0 := by
    by_cases hr : setPair i j w false false=z
    · have he : w=setPair i j z (w i) (w j) := by
        funext k
        by_cases hi : k=i
        · subst k
          simp [setPair,Function.update_apply,hne,hne.symm]
        by_cases hj : k=j
        · subst k
          simp [setPair,Function.update_apply,hne,hne.symm]
        have H:=congrFun hr k
        simp [setPair,Function.update_apply,hi,hj] at H ⊢
        exact H
      cases hi : w i <;> cases hj : w j
      · have hz' : w=z := by simpa [hi,hj,hzz] using he
        exact False.elim (hw (by simp [hz']))
      · have hv' : w=v := by simpa [hi,hj,v] using he
        exact False.elim (hw (by simp [hv']))
      · have hu' : w=u := by simpa [hi,hj,u] using he
        exact False.elim (hw (by simp [hu']))
      · simp [boost,tilt,hi,hj]
    · simp [boost,lowest,hr,z]
  have he : waveFischerMass (boost i j 1 (lowest f))=‖f‖^2+2*‖q‖^2 := by
    unfold waveFischerMass
    have hs : ({z,u,v}:Finset (Pattern s))⊆Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hs (fun w _ hw=>by rw [hout w hw,norm_zero]; norm_num)]
    simp [Finset.sum_insert,huz,hvz,huv,huz.symm,hvz.symm,huv.symm,hz,hu,hv] <;> ring
  rw [he]
  have H:=tk_boost_atom_norm_sq hne hf
  change ‖q‖^2≤((d:ℝ)+1)/8*‖f‖^2 at H
  linarith

theorem cluster_tensor_wave_mass (r : Fin a ⊕ Fin b ≃ Fin s)
    (F : Wave a) (G : Wave b) :
    waveFischerMass (clusterTensorLift r F G)=waveFischerMass F*waveFischerMass G := by
  unfold waveFischerMass
  rw [← Equiv.sum_comp (ChartBinding.clusterPatternEquiv r),Fintype.sum_prod_type]
  change (∑ u : Pattern a,∑ v : Pattern b,‖clusterTensorLift r F G (clusterPattern r u v)‖^2)=_
  simp only [clusterTensorLift,
    show ∀ u v,clusterPattern r u v ∘ clusterLeft r=u from
      fun u v=>funext (clusterPattern_left r u v),
    show ∀ u v,clusterPattern r u v ∘ clusterRight r=v from
      fun u v=>funext (clusterPattern_right r u v),
    Sector.cluster_tensor_norm,mul_pow,← Finset.mul_sum,← Finset.sum_mul]

end
end FQHEResearch.StaticD05
