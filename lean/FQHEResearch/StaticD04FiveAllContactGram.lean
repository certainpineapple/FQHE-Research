import FQHEResearch.StaticD04AllOrderOccupiedContactMass
import FQHEResearch.StaticD04AllOrderInternalConstantOverlap
import FQHEResearch.StaticD05FiveFullContactGram

namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 StaticD07 MvPolynomial
open Sector
open scoped StaticD04
noncomputable section
variable {s : ℕ}

theorem normalized_occupied_wave_all_contact {p : ℕ}
    {i j : Fin s} (hne : i≠j) {v : Axis s} (hu : dot v v=1) (hv : v i=v j)
    (n : ℕ) (F : Wave s) :
    contact i j p (occupiedWave v n F)=contact i j p (normalizedOccupiedWave v n F) := by
  rw [← normalized_occupied_wave_factor]
  exact all_internal_contact_constant hne hu hv p n _
    (fun b=>normalized_occupied_tail_vacuum v hu n (F b))

theorem five_all_pair_axis_mass {p M n : ℕ}
    (hn : M+5≤n) (e : Fin 5×Fin 5) (he : e∈fivePairSet)
    {x : P 5} {F : Wave 5} (hF : F∈Lifts (n+M) x) :
    (∑ A ∈ fiveAxisSet e,contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F)) ≤
      (1+10*eta (2/3:ℝ) (M+5) n)*contact e.1 e.2 p F := by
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
  have H := occupied_all_internal_contact_mass (I:=S) (p:=p) hlt.ne hn
    (fun A=>fiveAxis A.val) (fun A=>five_axis_unit (hA A)) hi
    (fun A B hab=>five_axis_overlap (hA A) (hA B) (fun he=>hab (Subtype.ext he))) hF
  have hcard : Fintype.card S≤10 := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq five_partition_card
  have hc : (Fintype.card S:ℝ)≤10 := by exact_mod_cast hcard
  have hnneg : 0≤eta (2/3:ℝ) (M+5) n := eta_nonneg (by norm_num)
  have H' : (∑ A : S,contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A.val) n F)) ≤
      (1+(Fintype.card S:ℝ)*eta (2/3:ℝ) (M+5) n)*contact e.1 e.2 p F := by
    have heq (A : S) := normalized_occupied_wave_all_contact (p:=p) hlt.ne (five_axis_unit (hA A)) (hi A) n F
    simp_rw [← heq]
    exact H
  rw [← Finset.sum_attach]
  change (∑ A ∈ S.attach,contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A.val) n F))≤_
  exact H'.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (mul_le_mul_of_nonneg_right hc hnneg) 1) (contact_nonneg _ _ _))


theorem five_full_all_contact_gram {p M n : ℕ}
    (hn : M+5≤n) {x : P 5} {F : Wave 5} (hF : F∈Lifts (n+M) x) :
    (∑ A ∈ fivePartitions,∑ e ∈ fiveInternal A,
      contact e.1 e.2 p (normalizedOccupiedWave (fiveAxis A) n F))≤
      (1+10*eta (2/3:ℝ) (M+5) n)*restricted p Finset.univ F := by
  rw [five_internal_incidence_sum,five_restricted_full_pairs,Finset.mul_sum]
  exact Finset.sum_le_sum fun e he=>five_all_pair_axis_mass hn e he hF


end
end FQHEResearch.StaticD05
