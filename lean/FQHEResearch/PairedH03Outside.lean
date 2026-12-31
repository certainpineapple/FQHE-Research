import FQHEResearch.PairedH03Paint

/-! Factor the sum of graphs whose local blue arrows remain internal.
The same exterior polynomial works for every internal choice. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

omit [Fintype I] in
theorem red_dvd (x : I → R) (hs : S ⊆ U) :
    red x S ∣ red x U := by
  apply dvd_trans _ (prod_dvd_prod_of_subset S U (fun i => rowProd x (U.erase i) i) hs)
  apply prod_dvd_prod_of_dvd
  intro i _
  exact prod_dvd_prod_of_subset _ _ _ (erase_subset_erase i hs)

omit [Fintype I] in
theorem row_separate (x : I → R) (hs : S ⊆ U) {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    rowProd x ((U.erase i).erase j) i =
      rowProd x ((S.erase i).erase j) i * rowProd x (U \ S) i := by
  have he : (U.erase i).erase j = (S.erase i).erase j ∪ (U \ S) := by
    ext l
    simp only [mem_erase,mem_union,mem_sdiff]
    by_cases h : l ∈ S
    · simp [h,hs h]
    have hl : l ≠ i := by rintro rfl; contradiction
    have hl' : l ≠ j := by rintro rfl; contradiction
    simp [hl,hl',h]
  rw [rowProd,he,prod_union]
  · rfl
  exact disjoint_left.mpr fun _ h g =>
    (mem_sdiff.mp g).2 (mem_erase.mp (mem_erase.mp h).2).2

omit [Fintype I] in
theorem blue_separate (z : R) (x : I → R) (hs : S ⊆ U)
    (h : admissible (S ∩ B) S p) (q : I → I) :
    blueTerm z x U B B (join (S ∩ B) p q) =
      blueTerm z x S (S ∩ B) (S ∩ B) p *
      (∏ i ∈ S ∩ B, rowProd x (U \ S) i) * blueTerm z x U B (B \ S) q := by
  have hd : Disjoint (S ∩ B) (B \ S) :=
    disjoint_left.mpr fun _ hi he => (mem_sdiff.mp he).2 (mem_inter.mp hi).1
  have hu : S ∩ B ∪ (B \ S) = B := by ext; simp; tauto
  unfold blueTerm
  rw [← prod_mul_distrib]
  conv_lhs => arg 1; rw [← hu]
  rw [prod_union hd]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have hm := (h.1 i hi).1
    rw [join,if_pos hi]
    simp only [blueRow,mem_inter,hm,true_and,
      row_separate x hs (mem_inter.mp hi).1 hm,mul_assoc]
  apply prod_congr rfl
  intro i hi
  rw [join,if_neg (disjoint_right.mp hd hi)]

theorem outside (z : R) (x : I → R) (hs : S ⊆ U) (B : Finset I) :
    ∃ Q, (∑ p ∈ closed (S ∩ B) (B \ S) S U, monomial z x U B p) =
      paint z x S (S ∩ B) * Q := by
  have he : S \ (S ∩ B) = S \ B := by ext; simp
  obtain ⟨G,hG⟩ := red_dvd x (sdiff_subset_sdiff hs (Subset.refl B))
  let M := ∏ i ∈ S ∩ B, rowProd x (U \ S) i
  refine ⟨G*M*blue z x U B (B \ S),?_⟩
  have hd : Disjoint S (B \ S) := disjoint_left.mpr fun _ hi hg => (mem_sdiff.mp hg).2 hi
  rw [sum_closed hs hd inter_subset_left,paint,he]
  unfold blue
  rw [mul_sum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  rw [monomial,hG,blue_separate z x hs (arrows_iff.mp hp)]
  unfold M
  ring

end FQHEResearch.PairedH03.Graph
