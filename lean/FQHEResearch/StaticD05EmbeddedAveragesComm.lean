import FQHEResearch.StaticD05EmbeddedSignedAverage

/-! The two disjoint restricted permutation averages commute,
and the physical product of two local character eigenstates is
fixed on the lowest (all cyclotron bars absent) component. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial JainA08Orbit
noncomputable section
variable {a b s : ℕ}

theorem cluster_perm_comm (r : Fin a ⊕ Fin b ≃ Fin s)
    (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    clusterPerm r σ * clusterPerm (flipClusterEquiv r) τ =
      clusterPerm (flipClusterEquiv r) τ * clusterPerm r σ := by
  have hL (j : Fin a) :
      clusterPerm (flipClusterEquiv r) τ (clusterLeft r j)=clusterLeft r j :=
    clusterPerm_right (flipClusterEquiv r) τ j
  have hR (j : Fin b) :
      clusterPerm (flipClusterEquiv r) τ (clusterRight r j)=clusterRight r (τ j) :=
    clusterPerm_left (flipClusterEquiv r) τ j
  apply Equiv.ext
  intro i
  obtain ⟨x,rfl⟩ := r.surjective i
  cases x with
  | inl j =>
    change clusterPerm r σ (clusterPerm (flipClusterEquiv r) τ (clusterLeft r j)) =
      clusterPerm (flipClusterEquiv r) τ (clusterPerm r σ (clusterLeft r j))
    simp only [hL,clusterPerm_left]
  | inr j =>
    change clusterPerm r σ (clusterPerm (flipClusterEquiv r) τ (clusterRight r j)) =
      clusterPerm (flipClusterEquiv r) τ (clusterPerm r σ (clusterRight r j))
    simp only [hR,clusterPerm_right]


theorem embedded_average_relabel_opposite_comm (r : Fin a ⊕ Fin b ≃ Fin s)
    (p : ℕ) (τ : Equiv.Perm (Fin b)) (F : Wave s) :
    relabelWave (clusterPerm (flipClusterEquiv r) τ) (embeddedSignedAverage r p F)=
      embeddedSignedAverage r p (relabelWave (clusterPerm (flipClusterEquiv r) τ) F) := by
  unfold embeddedSignedAverage
  simp only [relabel_wave_smul,relabel_wave_sum,relabel_wave_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [cluster_perm_comm r σ τ]

def embeddedAverageLinear (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ) : Wave s→ₗ[ℂ] Wave s where
  toFun := embeddedSignedAverage r p
  map_add' F G := by
    unfold embeddedSignedAverage
    have H (σ : Equiv.Perm (Fin a)) :
        relabelWave (clusterPerm r σ) (F+G)=relabelWave (clusterPerm r σ) F+relabelWave (clusterPerm r σ) G := by
      funext z
      simp [relabelWave]
    simp only [H,smul_add,Finset.sum_add_distrib]
  map_smul' c F := by
    unfold embeddedSignedAverage
    simp only [relabel_wave_smul,RingHom.id_apply]
    let k : ℂ := (Fintype.card (Equiv.Perm (Fin a)):ℂ)⁻¹
    let X : Equiv.Perm (Fin a) → Wave s := fun σ=>relabelWave (clusterPerm r σ) F
    change k • (∑ σ,character p σ • (c • X σ)) =
      c • (k • (∑ σ,character p σ • X σ))
    have H : (∑ σ,character p σ • (c • X σ))=
        c • (∑ σ,character p σ • X σ) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun σ _=>smul_comm (character p σ) c (X σ)
    calc
      _ = k • (c • (∑ σ,character p σ • X σ)) := congrArg (fun G : Wave s=>k • G) H
      _ = _ := smul_comm k c (∑ σ,character p σ • X σ)


theorem embedded_averages_comm (r : Fin a ⊕ Fin b ≃ Fin s)
    (p : ℕ) (F : Wave s) :
    embeddedSignedAverage (flipClusterEquiv r) p (embeddedSignedAverage r p F)=
      embeddedSignedAverage r p (embeddedSignedAverage (flipClusterEquiv r) p F) := by
  let L := embeddedAverageLinear r p
  change ((Fintype.card (Equiv.Perm (Fin b)):ℂ)⁻¹) •
    (∑ τ : Equiv.Perm (Fin b),character p τ • relabelWave (clusterPerm (flipClusterEquiv r) τ) (L F)) =
    L (((Fintype.card (Equiv.Perm (Fin b)):ℂ)⁻¹) •
      (∑ τ : Equiv.Perm (Fin b),character p τ • relabelWave (clusterPerm (flipClusterEquiv r) τ) F))
  simp only [map_smul,map_sum]
  apply congrArg (fun G : Wave s=>((Fintype.card (Equiv.Perm (Fin b)):ℂ)⁻¹) • G)
  apply Finset.sum_congr rfl
  intro τ _
  apply congrArg (fun G : Wave s=>character p τ • G)
  exact embedded_average_relabel_opposite_comm r p τ F


theorem embedded_average_fixed_product (r : Fin a ⊕ Fin b ≃ Fin s)
    (p : ℕ) {f : P a} {g : P b} {F : Wave s}
    (hF : F (fun _=>false)=rename (clusterLeft r) f*rename (clusterRight r) g)
    (hf : ∀ σ : Equiv.Perm (Fin a),rename σ f=character p σ • f) :
    embeddedSignedAverage r p F (fun _=>false)=F (fun _=>false) := by
  unfold embeddedSignedAverage
  simp only [Pi.smul_apply,Finset.sum_apply,relabelWave,Function.comp_def]
  have he (σ : Equiv.Perm (Fin a)) :
      character p σ • rename (clusterPerm r σ) (rename (clusterLeft r) f*rename (clusterRight r) g)=
        rename (clusterLeft r) f*rename (clusterRight r) g := by
    rw [map_mul,cluster_perm_rename_left,cluster_perm_rename_right,hf,map_smul,
      smul_mul_assoc,smul_smul,character_square,one_smul]
  simp only [hF,he,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_smul]

end
end FQHEResearch.StaticD05
