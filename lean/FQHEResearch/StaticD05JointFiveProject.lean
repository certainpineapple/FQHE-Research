import FQHEResearch.StaticD05FixedProjectionsSlice
import FQHEResearch.StaticD05EmbeddedAverageEnergy

/-! Actual five-projector composition on joint trimer/dimer coordinates.
The input has total physical degree 4(p-1), and all projections
preserve the exact original sector. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04
noncomputable section

theorem flip_cluster_twice {a b s : ℕ} (r : Fin a ⊕ Fin b ≃ Fin s) :
    flipClusterEquiv (flipClusterEquiv r)=r := by
  apply Equiv.ext
  intro z
  cases z <;> rfl

def jointFiveProject (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (u : Axis 3) (v : Axis 2) (F : Wave 5) : Wave 5 :=
  clusterDegreeProject r (p-1)
    (embeddedCOMProject r u
      (embeddedCOMProject (flipClusterEquiv r) v
        (embeddedSignedAverage r p (embeddedSignedAverage (flipClusterEquiv r) p F))))

theorem joint_five_project_degree (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (u : Axis 3) (v : Axis 2) {F : Wave 5} (hF : Degree (4*(p-1)) F) :
    Degree (4*(p-1)) (jointFiveProject p r u v F) :=
  cluster_degree_project_degree _ _ _
    (embedded_com_degree _ _ (embedded_com_degree _ _
      (embedded_signed_average_degree _ _ (embedded_signed_average_degree _ _ hF))))

private theorem commute_fixed_five {X : Type*} (A B C D E : X→X)
    (a : ∀ x,A (A x)=A x) (b : ∀ x,B (B x)=B x)
    (c : ∀ x,C (C x)=C x) (d : ∀ x,D (D x)=D x) (e : ∀ x,E (E x)=E x)
    (ab : Function.Commute A B) (ac : Function.Commute A C)
    (ad : Function.Commute A D) (ae : Function.Commute A E)
    (bc : Function.Commute B C) (bd : Function.Commute B D) (be : Function.Commute B E)
    (cd : Function.Commute C D) (ce : Function.Commute C E) (de : Function.Commute D E)
    (x : X) :
    let y := A (B (C (D (E x))))
    A y=y ∧ B y=y ∧ C y=y ∧ D y=y ∧ E y=y := by
  dsimp only
  refine ⟨a _,?_,?_,?_,?_⟩
  · rw [← ab _,b _]
  · rw [← ac _,← bc _,c _]
  · rw [← ad _,← bd _,← cd _,d _]
  · rw [← ae _,← be _,← ce _,← de _,e _]

theorem joint_five_project_fixed (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (u : Axis 3) (v : Axis 2) (hu : dot u u=1) (hv : dot v v=1)
    (hcu : ∀ i j,u i=u j) (hcv : ∀ i j,v i=v j)
    {F : Wave 5} (hF : Degree (4*(p-1)) F) :
    let G := jointFiveProject p r u v F
    clusterDegreeProject r (p-1) G=G ∧
    embeddedCOMProject r u G=G ∧ embeddedCOMProject (flipClusterEquiv r) v G=G ∧
    embeddedSignedAverage r p G=G ∧ embeddedSignedAverage (flipClusterEquiv r) p G=G := by
  let X := actualWaveDegreeSpace 5 (4*(p-1))
  let A : X→X := fun x=>⟨clusterDegreeProject r (p-1) x.val,
    cluster_degree_project_degree _ _ _ x.prop⟩
  let B : X→X := fun x=>⟨embeddedCOMProject r u x.val,embedded_com_degree _ _ x.prop⟩
  let C : X→X := fun x=>⟨embeddedCOMProject (flipClusterEquiv r) v x.val,embedded_com_degree _ _ x.prop⟩
  let D : X→X := fun x=>⟨embeddedSignedAverage r p x.val,embedded_signed_average_degree _ _ x.prop⟩
  let E : X→X := fun x=>⟨embeddedSignedAverage (flipClusterEquiv r) p x.val,embedded_signed_average_degree _ _ x.prop⟩
  have deg (x : X) : Degree (3*(p-1)+(p-1)) x.val := by
    rw [show 3*(p-1)+(p-1)=4*(p-1) by omega]
    exact x.prop
  have a : ∀ x,A (A x)=A x := fun x=>Subtype.ext (cluster_degree_project_idem r _ x.val)
  have b : ∀ x,B (B x)=B x := fun x=>Subtype.ext (embedded_com_project_idem r u hu x.val)
  have c : ∀ x,C (C x)=C x := fun x=>Subtype.ext (embedded_com_project_idem _ v hv x.val)
  have d : ∀ x,D (D x)=D x := fun x=>Subtype.ext (embedded_signed_average_idem r p x.val)
  have e : ∀ x,E (E x)=E x := fun x=>Subtype.ext (embedded_signed_average_idem _ p x.val)
  have ab : Function.Commute A B := fun x=>Subtype.ext (embedded_com_bidegree_left_comm r u _ x.val)
  have ac : Function.Commute A C := fun x=>Subtype.ext (embedded_com_bidegree_right_comm r v (deg x))
  have ad : Function.Commute A D := fun x=>Subtype.ext (embedded_average_bidegree_left_comm r p _ x.val)
  have ae : Function.Commute A E := fun x=>Subtype.ext (embedded_average_bidegree_right_comm r p (deg x))
  have bc : Function.Commute B C := fun x=>Subtype.ext (embedded_com_comm r u v hu hv x.val).symm
  have bd : Function.Commute B D := fun x=>Subtype.ext
    (vacuum_embedded_average_comm r (clusterAxis r u) p
      (cluster_axis_invariant_own r u hcu) x.val)
  have ce : Function.Commute C E := fun x=>Subtype.ext
    (vacuum_embedded_average_comm _ (clusterAxis (flipClusterEquiv r) v) p
      (cluster_axis_invariant_own _ v hcv) x.val)
  have cd : Function.Commute C D := fun x=>Subtype.ext
    (vacuum_embedded_average_comm r (clusterAxis (flipClusterEquiv r) v) p
      (cluster_axis_invariant_opposite r v) x.val)
  have be : Function.Commute B E := by
    intro x
    apply Subtype.ext
    have H := vacuum_embedded_average_comm (flipClusterEquiv r)
      (clusterAxis (flipClusterEquiv (flipClusterEquiv r)) u) p
      (cluster_axis_invariant_opposite (flipClusterEquiv r) u) x.val
    rw [flip_cluster_twice] at H
    exact H
  have de : Function.Commute D E := fun x=>Subtype.ext (embedded_averages_comm r p x.val).symm
  have H := commute_fixed_five A B C D E a b c d e ab ac ad ae bc bd be cd ce de ⟨F,hF⟩
  exact ⟨congrArg Subtype.val H.1,congrArg Subtype.val H.2.1,congrArg Subtype.val H.2.2.1,
    congrArg Subtype.val H.2.2.2.1,congrArg Subtype.val H.2.2.2.2⟩

theorem joint_five_project_admissible (p : ℕ) (r : Fin 3 ⊕ Fin 2 ≃ Fin 5)
    (u : Axis 3) (v : Axis 2) (hu : dot u u=1) (hv : dot v v=1)
    (hcu : ∀ i j,u i=u j) (hcv : ∀ i j,v i=v j)
    {F : Wave 5} (hF : Degree (4*(p-1)) F) :
    ∃ G : actualJointSpace p r,G.val.val=jointFiveProject p r u v F := by
  let G := jointFiveProject p r u v F
  have hG := joint_five_project_degree p r u v hF
  have hf := joint_five_project_fixed p r u v hu hv hcu hcv hF
  have hd : Degree (3*(p-1)+(p-1)) G := by
    rw [show 3*(p-1)+(p-1)=4*(p-1) by omega]
    exact hG
  have he : Degree ((p-1)+3*(p-1)) G := by
    rw [add_comm]
    exact hd
  have hb : clusterDegreeProject (flipClusterEquiv r) (3*(p-1)) G=G :=
    (cluster_degree_project_flip r hd).symm.trans hf.1
  refine ⟨⟨⟨G,hG⟩,?_⟩,rfl⟩
  simp only [actualJointSpace,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  exact ⟨fun z w=>fixed_projections_slice_mem r p hd u hu hcu hf.1 hf.2.1 hf.2.2.2.1 z w,
    fun z w=>fixed_projections_slice_mem (flipClusterEquiv r) p he v hv hcv hb hf.2.2.1 hf.2.2.2.2 z w⟩

end
end FQHEResearch.StaticD05
