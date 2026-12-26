import FQHEResearch.JainElectronicSaturation

open scoped BigOperators
namespace FQHEResearch.JainElectronicOrientation
open FQHEResearch.JainSlaterFrame
open FQHEResearch.JainRowSaturation
open FQHEResearch.JainElectronicSaturation
open FQHEResearch.JainProjectedCoefficient
open FQHEResearch.JainSaturatedDegree

theorem actual_row_in_prefix_diff {n : ℕ}
    (σ : Equiv.Perm (Fin n × Bool)) (i : Fin n) (b : Bool) :
    sortedRowIndex (σ (i,b)) ∈
      rowPrefixSet i.isLt σ \ rowPrefixSet i.isLt.le σ := by
  classical
  apply Finset.mem_sdiff.mpr
  constructor
  · apply Finset.mem_map.mpr
    exact ⟨(⟨i.val,by omega⟩,b),Finset.mem_univ _,rfl⟩
  · intro he
    obtain ⟨d,_,hd⟩ := Finset.mem_map.mp he
    change sortedRowIndex (σ (prefixEmbed i.isLt.le d))=
      sortedRowIndex (σ (i,b)) at hd
    have heq := σ.injective (sortedRowIndex_injective n hd)
    have hv := congrArg (fun z : Fin n × Bool => z.1.val) heq
    change d.1.val=i.val at hv
    have hdlt := d.1.isLt
    omega

/-- The actual two Slater rows in each output pair have one
lower and one upper shift, including the left boundary. -/
theorem actual_row_pair_labels {n : ℕ} (σ : Equiv.Perm (Fin n × Bool))
    (hsat : ∀ j (hj : j≤n),
      (∑ r ∈ Finset.range (2*j),shiftedRow r)=
      ∑ r ∈ rowPrefixSet hj σ,shiftedRow r)
    (i : Fin n) :
    ((rowLabel (σ (i,false))).val=i.val ∧
      (rowLabel (σ (i,true))).val=i.val+1) ∨
    ((rowLabel (σ (i,false))).val=i.val+1 ∧
      (rowLabel (σ (i,true))).val=i.val) := by
  classical
  let a := sortedRowIndex (σ (i,false))
  let b := sortedRowIndex (σ (i,true))
  let U := rowPrefixSet i.isLt σ
  let S := rowPrefixSet i.isLt.le σ
  have ha : a∈U\S := actual_row_in_prefix_diff σ i false
  have hb : b∈U\S := actual_row_in_prefix_diff σ i true
  have hab : a≠b := by
    intro h
    have he := σ.injective (sortedRowIndex_injective n h)
    have hh := congrArg Prod.snd he
    contradiction
  rw [← sortedRowIndex_weight,← sortedRowIndex_weight]
  change (shiftedRow a=i.val ∧ shiftedRow b=i.val+1) ∨
    (shiftedRow a=i.val+1 ∧ shiftedRow b=i.val)
  by_cases hi : i.val=0
  · have hUcard : U.card=2 := by
      rw [rowPrefixSet_card]
      omega
    have hsub : ({a,b} : Finset ℕ)⊆U := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (Finset.mem_sdiff.mp ha).1
      · exact (Finset.mem_sdiff.mp hb).1
    have hUeq : ({a,b} : Finset ℕ)=U :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hab,hUcard])
    have hu := even_prefix_rows (i.val+1) (by omega) U
      (rowPrefixSet_card i.isLt σ) (hsat _ i.isLt)
    have h0 : 0∈U := hu.1 0 (by omega)
    rw [← hUeq] at h0
    simp only [Finset.mem_insert,Finset.mem_singleton] at h0
    have hA := hu.2 a (Finset.mem_sdiff.mp ha).1
    have hB := hu.2 b (Finset.mem_sdiff.mp hb).1
    unfold shiftedRow
    omega
  · obtain ⟨x,y,_,_,hxy,hx,hy,he⟩ := saturated_internal_pair i.val
      (by omega) S U (rowPrefixSet_card i.isLt.le σ)
      (rowPrefixSet_card i.isLt σ) (hsat _ i.isLt.le) (hsat _ i.isLt)
    rw [he] at ha hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with hax|hay <;> rcases hb with hbx|hby
    · exact (hab (hax.trans hbx.symm)).elim
    · exact Or.inl ⟨by simpa only [hax] using hx,by simpa only [hby] using hy⟩
    · exact Or.inr ⟨by simpa only [hay] using hy,by simpa only [hbx] using hx⟩
    · exact (hab (hay.trans hby.symm)).elim

/-- Every actual matching row permutation has a canonical local
orientation, and is therefore one of the terms in the already
factored displacement-compatible determinant. -/
theorem matched_row_orientation {n q : ℕ} (hq : 1≤q)
    (π : Fin q → Equiv.Perm (Fin n × Bool)) (σ : Equiv.Perm (Fin n × Bool))
    (m : Fin n × Bool → ℕ) (hmatch : ∀ i,shiftedOutput π σ i=m i)
    (hroot : ∀ j (hj : j≤n),
      (∑ c : Fin j × Bool,m (prefixEmbed hj c))=rootAdjusted q j) :
    ∃ o : Fin n → Equiv.Perm Bool, ∀ c,
      rowLabel (σ c)=columnLabel o c := by
  classical
  have hs : ∀ j (hj : j≤n),
      (∑ r ∈ Finset.range (2*j),shiftedRow r)=
      ∑ r ∈ rowPrefixSet hj σ,shiftedRow r :=
    fun j hj => (matched_prefix_saturation hq hj π σ m hmatch (hroot j hj)).2
  let o : Fin n → Equiv.Perm Bool := fun i =>
    if (rowLabel (σ (i,false))).val=i.val then Equiv.refl Bool
    else Equiv.swap false true
  refine ⟨o,?_⟩
  rintro ⟨i,b⟩
  rcases actual_row_pair_labels σ hs i with h|h
  · have ho : o i=Equiv.refl Bool := if_pos h.1
    change rowLabel (σ (i,b))=rowLabel (i,o i b)
    rw [ho]
    apply Fin.ext
    cases b
    · exact h.1
    · exact h.2
  · obtain ⟨hf,ht⟩ := h
    have hh : (rowLabel (σ (i,false))).val≠i.val := by omega
    have ho : o i=Equiv.swap false true := if_neg hh
    change rowLabel (σ (i,b))=rowLabel (i,o i b)
    rw [ho]
    cases b
    · rw [Equiv.swap_apply_left]
      exact Fin.ext hf
    · rw [Equiv.swap_apply_right]
      exact Fin.ext ht

end FQHEResearch.JainElectronicOrientation
