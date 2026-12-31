import FQHEResearch.StaticD04TKLocalCorrection
import FQHEResearch.StaticD04SharpProjectionGram
import FQHEResearch.StaticD04FiveAllNearTail
import FQHEResearch.StaticD04FiveAllContactGram

namespace FQHEResearch.StaticD05
open StaticD03 StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

theorem eta_degree_mono {ρ : ℝ} (hρ : 0≤ρ) {D E : ℕ} (hD : D≤E) (n : ℕ) :
    eta ρ D n≤eta ρ E n := by
  unfold eta
  calc
    (∑ j∈Finset.range (D+1),etaTerm ρ D n j) ≤
      ∑ j∈Finset.range (D+1),etaTerm ρ E n j := by
      refine Finset.sum_le_sum fun j _=>?_
      unfold etaTerm
      gcongr
      exact Nat.choose_le_choose _ hD
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hD))
      (fun j _ _=>etaTerm_nonneg hρ)

theorem five_packet_tk_gram {n : ℕ} (hn : 9≤n) :
    |‖fivePacketOrbit 1 n‖^2-10|≤10*a (2/3:ℝ) 9 10 n := by
  classical
  let v : ↥fivePartitions→P 5 := fun A=>fiveSignedPacket A.val 1 n
  have hc (A : ↥fivePartitions) : A.val.card=3 := (Finset.mem_filter.mp A.prop).2
  have hu (A : ↥fivePartitions) : ‖v A‖=1 := five_signed_packet_norm (hc A) 1 n
  have hcard : Fintype.card ↥fivePartitions=10 := (Fintype.card_coe fivePartitions).trans five_partition_card
  have hs : Four.Separated (eta (2/3:ℝ) 9 n) v := by
    intro A B hne
    have hne' : A.val≠B.val := fun h=>hne (Subtype.ext h)
    rw [hu,hu,mul_one,mul_one]
    refine (five_signed_packet_overlap (hc A) (hc B) hne' (by omega : 4*1≤n)).trans ?_
    exact eta_degree_mono (by norm_num) (by norm_num : 4*1≤9) n
  have hm : Four.mass v=10 := by
    unfold Four.mass
    simp [hu,hcard,nsmul_eq_mul]
    exact_mod_cast five_partition_card
  have ho : (∑ A : ↥fivePartitions,v A)=fivePacketOrbit 1 n := by
    unfold fivePacketOrbit
    exact (Finset.sum_subtype fivePartitions (by simp) (fun A=>fiveSignedPacket A 1 n)).symm
  have H:=Four.sharp_gram_error (eta (2/3:ℝ) 9 n) (eta_nonneg (by norm_num)) v hs
  rw [ho,hm,hcard] at H
  unfold a
  norm_num at H ⊢
  convert H using 1 <;> ring

theorem five_axis_count_le_nine : ∀ e∈fivePairSet,(fiveAxisSet e).card≤9 := by decide +kernel

theorem five_tk_pair_axis_mass {n : ℕ} (hn : 9≤n)
    (e : Fin 5×Fin 5) (he : e∈fivePairSet)
    {x : P 5} {F : Wave 5} (hF : F∈Lifts (n+4) x) :
    (∑ A ∈ fiveAxisSet e,contact e.1 e.2 2 (normalizedOccupiedWave (fiveAxis A) n F))≤
      (1+a (2/3:ℝ) 9 10 n)*contact e.1 e.2 2 F := by
  classical
  let S := fiveAxisSet e
  have hlt : e.1<e.2 := (Finset.mem_filter.mp he).2
  have hA (A : S) : A.val.card=3 :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp A.prop).1).2
  have hi (A : S) : fiveAxis A.val e.1=fiveAxis A.val e.2 := by
    have h := (Finset.mem_filter.mp (Finset.mem_filter.mp A.prop).2).2.2
    by_cases he₁ : e.1∈A.val
    · simp [fiveAxis,rawFiveAxis,he₁,h.mp he₁]
    · have he₂ : e.2∉A.val := fun hh=>he₁ (h.mpr hh)
      simp [fiveAxis,rawFiveAxis,he₁,he₂]
  have H := occupied_all_internal_contact_mass (I:=S) (p:=2) (M:=4) hlt.ne hn
    (fun A=>fiveAxis A.val) (fun A=>five_axis_unit (hA A)) hi
    (fun A B hab=>five_axis_overlap (hA A) (hA B) (fun he=>hab (Subtype.ext he))) hF
  have hcard : Fintype.card S≤9 := by rw [Fintype.card_coe]; exact five_axis_count_le_nine e he
  have hc : (Fintype.card S:ℝ)≤9 := by exact_mod_cast hcard
  have H' : (∑ A : S,contact e.1 e.2 2 (normalizedOccupiedWave (fiveAxis A.val) n F)) ≤
      (1+(Fintype.card S:ℝ)*eta (2/3:ℝ) 9 n)*contact e.1 e.2 2 F := by
    have heq (A : S) := normalized_occupied_wave_all_contact (p:=2) hlt.ne (five_axis_unit (hA A)) (hi A) n F
    simp_rw [← heq]
    exact H
  rw [← Finset.sum_attach]
  change (∑ A∈S.attach,contact e.1 e.2 2 (normalizedOccupiedWave (fiveAxis A.val) n F))≤_
  have ha : a (2/3:ℝ) 9 10 n=9*eta (2/3:ℝ) 9 n := by norm_num [a]
  rw [ha]
  exact H'.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right hc (eta_nonneg (by norm_num))) 1)
    (contact_nonneg _ _ _))

theorem five_tk_full_contact_gram {n : ℕ} (hn : 9≤n) {x : P 5} {F : Wave 5}
    (hF : F∈Lifts (n+4) x) :
    (∑ A ∈ fivePartitions,∑ e ∈ fiveInternal A,
      contact e.1 e.2 2 (normalizedOccupiedWave (fiveAxis A) n F))≤
      (1+a (2/3:ℝ) 9 10 n)*Sector.restricted 2 Finset.univ F := by
  rw [five_internal_incidence_sum,five_restricted_full_pairs,Finset.mul_sum]
  exact Finset.sum_le_sum fun e he=>five_tk_pair_axis_mass hn e he hF

end
end FQHEResearch.StaticD05
