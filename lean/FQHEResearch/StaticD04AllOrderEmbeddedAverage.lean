import FQHEResearch.StaticD04AllOrderSwapContact
import FQHEResearch.StaticD05EmbeddedAverageEnergy

/-! All-p physical signed averaging on both embedded clusters.
No separate spectator-slice Parseval is needed for the symmetry
projection: exact ordered-edge covariance proves the sum bound. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 JainA08Orbit MvPolynomial
open scoped StaticD04
noncomputable section
variable {a b s : ℕ}

theorem all_contact_average_le {T : Type*} [Fintype T] [Nonempty T]
    {p : ℕ} {i j : Fin s} (hne : i≠j) (F : T→Wave s) :
    contact i j p (((Fintype.card T:ℂ)⁻¹) • ∑ t,F t) ≤
      ((Fintype.card T:ℝ)⁻¹)*∑ t,contact i j p (F t) := by
  simp only [all_contact_mass hne,Four.mass,map_smul,map_sum]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _=>?_
  exact norm_average_sq_le (fun t=>allWeightedRow p i j z (F t))

theorem embedded_signed_average_all_contact_bound (r : Fin a ⊕ Fin b ≃ Fin s)
    {p : ℕ} {i j : Fin s} (hne : i≠j) (F : Wave s) :
    contact i j p (embeddedSignedAverage r p F) ≤
      ((Fintype.card (Equiv.Perm (Fin a)):ℝ)⁻¹)*
        ∑ σ : Equiv.Perm (Fin a),contact i j p (relabelWave (clusterPerm r σ) F) := by
  unfold embeddedSignedAverage
  have H := all_contact_average_le (p:=p) hne
    (fun σ : Equiv.Perm (Fin a)=>character p σ • relabelWave (clusterPerm r σ) F)
  simpa only [all_contact_smul hne,physical_character_norm,one_pow,one_mul] using H

theorem embedded_signed_average_right_all_contact_le (r : Fin a ⊕ Fin b ≃ Fin s)
    {p : ℕ} {i j : Fin b} (hne : i≠j) (F : Wave s) :
    contact (clusterRight r i) (clusterRight r j) p (embeddedSignedAverage r p F)≤
      contact (clusterRight r i) (clusterRight r j) p F := by
  have hi : Function.Injective (clusterRight r) := r.injective.comp Sum.inr_injective
  have hne' : clusterRight r i≠clusterRight r j := fun h=>hne (hi h)
  have H := embedded_signed_average_all_contact_bound r hne' (p:=p) F
  have he (σ : Equiv.Perm (Fin a)) :
      contact (clusterRight r i) (clusterRight r j) p (relabelWave (clusterPerm r σ) F)=
        contact (clusterRight r i) (clusterRight r j) p F := by
    simpa only [clusterPerm_right] using relabel_all_contact (clusterPerm r σ) hne' p F
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at H
  have hN : (Fintype.card (Equiv.Perm (Fin a)):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← mul_assoc,inv_mul_cancel₀ hN,one_mul] at H
  exact H

def embeddedOrderedContact (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ) (F : Wave s) :=
  ∑ z : Fin a × Fin a,if z.1=z.2 then 0 else contact (clusterLeft r z.1) (clusterLeft r z.2) p F

theorem embedded_ordered_relabel (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ)
    (σ : Equiv.Perm (Fin a)) (F : Wave s) :
    embeddedOrderedContact r p (relabelWave (clusterPerm r σ) F)=embeddedOrderedContact r p F := by
  unfold embeddedOrderedContact
  rw [← Equiv.sum_comp (Equiv.prodCongr σ σ)]
  refine Finset.sum_congr rfl fun z _=>?_
  by_cases h : z.1=z.2
  · simp [h]
  · have hσ : σ z.1≠σ z.2 := fun he=>h (σ.injective he)
    have hinj : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
    have h' : clusterLeft r z.1≠clusterLeft r z.2 := fun he=>h (hinj he)
    change (if σ z.1=σ z.2 then 0 else contact (clusterLeft r (σ z.1)) (clusterLeft r (σ z.2)) p (relabelWave (clusterPerm r σ) F)) = _
    rw [if_neg hσ,if_neg h]
    simpa only [clusterPerm_left] using
      relabel_all_contact (clusterPerm r σ) h' p F

theorem embedded_ordered_average_le (r : Fin a ⊕ Fin b ≃ Fin s) (p : ℕ) (F : Wave s) :
    embeddedOrderedContact r p (embeddedSignedAverage r p F)≤embeddedOrderedContact r p F := by
  let N := (Fintype.card (Equiv.Perm (Fin a)):ℝ)
  have hN : N≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hinj : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  have h (z : Fin a × Fin a) :
      (if z.1=z.2 then 0 else contact (clusterLeft r z.1) (clusterLeft r z.2) p
        (embeddedSignedAverage r p F)) ≤ N⁻¹*∑ σ : Equiv.Perm (Fin a),
        if z.1=z.2 then 0 else contact (clusterLeft r z.1) (clusterLeft r z.2) p
          (relabelWave (clusterPerm r σ) F) := by
    by_cases hz : z.1=z.2
    · simp [hz]
    · simp only [if_neg hz]
      exact embedded_signed_average_all_contact_bound r (fun he=>hz (hinj he)) F
  calc
    _ ≤ ∑ z : Fin a × Fin a,N⁻¹*∑ σ : Equiv.Perm (Fin a),
        if z.1=z.2 then 0 else contact (clusterLeft r z.1) (clusterLeft r z.2) p
          (relabelWave (clusterPerm r σ) F) := Finset.sum_le_sum fun z _=>h z
    _ = N⁻¹*∑ σ : Equiv.Perm (Fin a),embeddedOrderedContact r p (relabelWave (clusterPerm r σ) F) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      rfl
    _ = _ := by
      simp only [embedded_ordered_relabel,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change N⁻¹*(N*embeddedOrderedContact r p F)=_
      rw [← mul_assoc,inv_mul_cancel₀ hN,one_mul]

end
end FQHEResearch.StaticD05
