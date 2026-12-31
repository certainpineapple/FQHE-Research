import FQHEResearch.StaticD05ContactConvexAverage
import FQHEResearch.StaticD05Three

/-! Complete ordered sum over distinct internal particle pairs.
Its exact relation to the trimer/dimer original unordered energies
uses proved orientation symmetry, not an assumed factor of two. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

def orderedContact (p : ℕ) (F : Wave s) :=
  ∑ z : Fin s × Fin s,if z.1=z.2 then 0 else contact z.1 z.2 p F

theorem ordered_contact_relabel (σ : Equiv.Perm (Fin s)) {p : ℕ}
    (hp : p=1 ∨ p=2) (F : Wave s) :
    orderedContact p (relabelWave σ F)=orderedContact p F := by
  unfold orderedContact
  rw [← Equiv.sum_comp (Equiv.prodCongr σ σ)]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : z.1=z.2
  · simp [h]
  · have hσ : σ z.1≠σ z.2 := fun he=>h (σ.injective he)
    change (if σ z.1=σ z.2 then 0 else contact (σ z.1) (σ z.2) p
      (relabelWave σ F)) = _
    simp only [if_neg hσ,if_neg h,relabel_contact σ h hp]

theorem ordered_contact_signed_average_le {p : ℕ} (hp : p=1 ∨ p=2) (F : Wave s) :
    orderedContact p (signedWaveAverage p F)≤orderedContact p F := by
  let N := (Fintype.card (Equiv.Perm (Fin s)):ℝ)
  have hN : N≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h (z : Fin s × Fin s) :
      (if z.1=z.2 then 0 else contact z.1 z.2 p (signedWaveAverage p F)) ≤
        N⁻¹*∑ σ : Equiv.Perm (Fin s),
          if z.1=z.2 then 0 else contact z.1 z.2 p (relabelWave σ F) := by
    by_cases hz : z.1=z.2
    · simp [hz]
    · simp only [if_neg hz]
      exact actual_contact_signed_average_le hp hz F
  calc
    _ ≤ ∑ z : Fin s × Fin s,N⁻¹*∑ σ : Equiv.Perm (Fin s),
          if z.1=z.2 then 0 else contact z.1 z.2 p (relabelWave σ F) :=
      Finset.sum_le_sum fun z _=>h z
    _ = N⁻¹*∑ σ : Equiv.Perm (Fin s),orderedContact p (relabelWave σ F) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      rfl
    _ = _ := by
      simp only [ordered_contact_relabel _ hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change N⁻¹*(N*orderedContact p F)=orderedContact p F
      rw [← mul_assoc,inv_mul_cancel₀ hN,one_mul]

theorem ordered_contact_trimer {p : ℕ} (hp : p=1 ∨ p=2) (F : Wave 3) :
    orderedContact p F=2*(∑ k,tripleEdge p k F) := by
  unfold orderedContact
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three,tripleEdge,edge]
  simp only [if_neg (by decide : (0:Fin 3)≠2),if_neg (by decide : (1:Fin 3)≠2),
    if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1)]
  rw [swap_actual_contact hp (by decide : (0:Fin 3)≠1) F,
    swap_actual_contact hp (by decide : (0:Fin 3)≠2) F,
    swap_actual_contact hp (by decide : (1:Fin 3)≠2) F]
  ring

theorem ordered_contact_dimer {p : ℕ} (hp : p=1 ∨ p=2) (F : Wave 2) :
    orderedContact p F=2*contact 0 1 p F := by
  unfold orderedContact
  rw [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two]
  rw [swap_actual_contact hp (by decide : (0:Fin 2)≠1) F]
  ring

theorem signed_average_trimer_le {p : ℕ} (hp : p=1 ∨ p=2) (F : Wave 3) :
    (∑ k,tripleEdge p k (signedWaveAverage p F))≤∑ k,tripleEdge p k F := by
  have h := ordered_contact_signed_average_le hp F
  rw [ordered_contact_trimer hp,ordered_contact_trimer hp] at h
  linarith

theorem signed_average_dimer_le {p : ℕ} (hp : p=1 ∨ p=2) (F : Wave 2) :
    contact 0 1 p (signedWaveAverage p F)≤contact 0 1 p F := by
  have h := ordered_contact_signed_average_le hp F
  rw [ordered_contact_dimer hp,ordered_contact_dimer hp] at h
  linarith

end
end FQHEResearch.StaticD05
