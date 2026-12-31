import FQHEResearch.StaticD04TKPhysicalCrossWindow
import FQHEResearch.StaticD04TKRowFamilyBounds
import FQHEResearch.StaticD04AllOrderInternalConstantOverlap
import FQHEResearch.StaticD05FiveMissingTriple

namespace FQHEResearch.StaticD05.Sector
open StaticD03.Plane StaticD04 StaticD07 StaticD01 MvPolynomial
open scoped StaticD04 InnerProductSpace
noncomputable section

abbrev TKRestrictedIndex := Fin 5 × (Fin 5 × (Pattern 5 × (Order 2 × Fin 3)))

def tkRestrictedRows (I : Labels 5) (q : Fin 5→Fin 5→Prop) [DecidableRel q]
    (F : Wave 5) : TKRestrictedIndex→P 5 := fun z=>
  if z.1∈I ∧ z.2.1∈I ∧ z.1<z.2.1 ∧ q z.1 z.2.1 then
    allWeightedRow 2 z.1 z.2.1 z.2.2 F else 0

theorem tk_restricted_rows_mass (I : Labels 5) (q : Fin 5→Fin 5→Prop) [DecidableRel q]
    (F : Wave 5) :
    Four.mass (tkRestrictedRows I q F)=
      ∑ i∈I,∑ j∈I,if i<j ∧ q i j then contact i j 2 F else 0 := by
  unfold Four.mass
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have H (i j : Fin 5) :
      (∑ b : Pattern 5,∑ o : Order 2,∑ k : Fin 3,
        ‖tkRestrictedRows I q F (i,j,b,o,k)‖^2)=
      if i∈I ∧ j∈I then (if i<j ∧ q i j then contact i j 2 F else 0) else 0 := by
    by_cases h : i∈I ∧ j∈I ∧ i<j ∧ q i j
    · rw [if_pos ⟨h.1,h.2.1⟩,if_pos h.2.2]
      rw [all_contact_mass h.2.2.1.ne]
      simp only [tkRestrictedRows,h,if_pos,Four.mass,Fintype.sum_prod_type,true_and,if_true]
    · simp only [tkRestrictedRows,h,if_false,norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero]
      by_cases hi : i∈I
      · by_cases hj : j∈I
        · have h' : ¬(i<j ∧ q i j) := fun he=>h ⟨hi,hj,he⟩
          simp [hi,hj,h']
        · simp [hi,hj]
      · simp [hi]
  simp only [H]
  have HS (i : Fin 5) :
      (∑ j : Fin 5,if i∈I ∧ j∈I then
        (if i<j ∧ q i j then contact i j 2 F else 0) else 0)=
      if i∈I then (∑ j∈I,if i<j ∧ q i j then contact i j 2 F else 0) else 0 := by
    by_cases hi : i∈I
    · simp only [hi,true_and,if_true]
      rw [← Finset.sum_filter]
      simp
    · simp [hi]
  simp only [HS]
  rw [← Finset.sum_filter]
  simp

private theorem tk_axis_internal_eq (A : Labels 5) {i j : Fin 5} (h : i∈A ↔ j∈A) :
    fiveAxis A i=fiveAxis A j := by
  by_cases hi : i∈A
  · simp [fiveAxis,rawFiveAxis,hi,h.mp hi]
  · have hj : j∉A := fun he=>hi (h.mpr he)
    simp [fiveAxis,rawFiveAxis,hi,hj]

abbrev TKPartition := {A : Labels 5 // A∈fivePartitions}

def tkInternalRows (I : Labels 5) (n : ℕ) (G : Labels 5→Wave 5)
    (A : TKPartition) : TKRestrictedIndex→P 5 :=
  tkRestrictedRows I (fun i j=>i∈A.val ↔ j∈A.val)
    (factorWave (normalizedAxisPower (fiveAxis A.val) n) (G A.val))

def tkCrossRows (I : Labels 5) (n : ℕ) (G : Labels 5→Wave 5)
    (A : TKPartition) : TKRestrictedIndex→P 5 :=
  tkRestrictedRows I (fun i j=>¬(i∈A.val ↔ j∈A.val))
    (factorWave (normalizedAxisPower (fiveAxis A.val) n) (G A.val))

theorem tk_internal_mass (I : Labels 5) (n : ℕ) (G : Labels 5→Wave 5)
    (hV : ∀ A∈fivePartitions,∀ b,lower (fiveAxis A) (G A b)=0)
    (A : TKPartition) :
    Four.mass (tkInternalRows I n G A)=fiveRestrictedInternal 2 A.val I (G A.val) := by
  rw [tkInternalRows,tk_restricted_rows_mass]
  unfold fiveRestrictedInternal
  refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
  split_ifs with h
  · exact all_internal_contact_constant h.1.ne (five_axis_unit (Finset.mem_filter.mp A.property).2)
      (tk_axis_internal_eq A.val h.2) 2 n (G A.val) (hV _ A.property)
  · rfl

theorem tk_internal_family_separated (I : Labels 5) {n : ℕ} (hn : 9≤n)
    (G : Labels 5→Wave 5)
    (hG : ∀ A∈fivePartitions,G A∈Lifts 4 (fiveLocalInput A 1))
    (hV : ∀ A∈fivePartitions,∀ b,lower (fiveAxis A) (G A b)=0)
    (z : TKRestrictedIndex) :
    Four.Separated (eta (2/3:ℝ) 9 n) (fun A : TKPartition=>tkInternalRows I n G A z) := by
  intro A B hAB
  rcases z with ⟨i,j,u⟩
  let V (C : TKPartition) : P 5 := allWeightedRow 2 i j u
    (factorWave (normalizedAxisPower (fiveAxis C.val) n) (G C.val))
  let Q (C : TKPartition) : Prop := i∈I ∧ j∈I ∧ i<j ∧ (i∈C.val ↔ j∈C.val)
  letI (C : TKPartition) : Decidable (Q C) :=
    inferInstanceAs (Decidable (i∈I ∧ j∈I ∧ i<j ∧ (i∈C.val ↔ j∈C.val)))
  change ‖⟪(if Q A then V A else 0),(if Q B then V B else 0)⟫_ℂ‖≤
    eta (2/3:ℝ) 9 n*‖if Q A then V A else 0‖*‖if Q B then V B else 0‖
  split_ifs with hA hB
  · change i∈I ∧ j∈I ∧ i<j ∧ (i∈A.val ↔ j∈A.val) at hA
    change i∈I ∧ j∈I ∧ i<j ∧ (i∈B.val ↔ j∈B.val) at hB
    have hne : A.val≠B.val := fun h=>hAB (Subtype.ext h)
    have hcA := (Finset.mem_filter.mp A.property).2
    have hcB := (Finset.mem_filter.mp B.property).2
    have H := all_weighted_internal_overlap hA.2.2.1.ne (by omega : 4+5≤n)
      (five_axis_unit hcA) (five_axis_unit hcB)
      (tk_axis_internal_eq A.val hA.2.2.2) (tk_axis_internal_eq B.val hB.2.2.2)
      (five_axis_overlap hcA hcB hne) (hG _ A.property) (hG _ B.property)
      (hV _ A.property) (hV _ B.property) u
    exact H.trans_eq (by ring)
  all_goals simp

theorem tk_cross_mass (I : Labels 5) {n : ℕ} (hn : 9≤n)
    (G : Labels 5→Wave 5)
    (hG : ∀ A∈fivePartitions,G A∈Lifts 4 (fiveLocalInput A 1))
    (hV : ∀ A∈fivePartitions,∀ b,lower (fiveAxis A) (G A b)=0)
    (hR : ∀ A∈fivePartitions,waveFischerMass (G A)≤4)
    (A : TKPartition) :
    Four.mass (tkCrossRows I n G A)≤45*tau (7/12:ℝ) 9 4 n*4 := by
  rw [tkCrossRows,tk_restricted_rows_mass]
  let T : Finset (Fin 5×Fin 5) := (I×ˢI).filter (fun e=>e.1<e.2 ∧ ¬(e.1∈A.val ↔ e.2∈A.val))
  let B : Finset (Fin 5×Fin 5) := Finset.univ.filter (fun e=>e.1<e.2)
  have hprod : (∑ e ∈ I ×ˢ I,
      if e.1<e.2 ∧ ¬(e.1∈A.val ↔ e.2∈A.val) then
        contact e.1 e.2 2 (factorWave (normalizedAxisPower (fiveAxis A.val) n) (G A.val)) else 0)=
      ∑ i∈I,∑ j∈I,if i<j ∧ ¬(i∈A.val ↔ j∈A.val) then
        contact i j 2 (factorWave (normalizedAxisPower (fiveAxis A.val) n) (G A.val)) else 0 := by
    rw [Finset.sum_product]
  rw [← hprod,← Finset.sum_filter]
  change (∑ e∈T,contact e.1 e.2 2 (factorWave (normalizedAxisPower (fiveAxis A.val) n) (G A.val)))≤_
  have hT : T⊆B := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩
  have hcard : T.card≤10 := (Finset.card_le_card hT).trans_eq (by decide : B.card=10)
  have ht : 0≤tau (7/12:ℝ) 9 4 n := tau_nonneg (by norm_num)
  have he (e : Fin 5×Fin 5) (he : e∈T) :
      contact e.1 e.2 2 (factorWave (normalizedAxisPower (fiveAxis A.val) n) (G A.val))≤
      (9/2:ℝ)*tau (7/12:ℝ) 9 4 n*4 := by
    have hh := (Finset.mem_filter.mp he).2
    exact (five_tk_cross_contact (Finset.mem_filter.mp A.property).2 hh.1.ne hh.2
      (by omega : 4≤n) (hG _ A.property) (hV _ A.property)).trans
      (mul_le_mul_of_nonneg_left (hR _ A.property) (by positivity))
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcard' : (T.card:ℝ)≤10 := by exact_mod_cast hcard
  nlinarith [mul_le_mul_of_nonneg_right hcard' (show 0≤(9/2:ℝ)*tau (7/12:ℝ) 9 4 n*4 by positivity)]

end
end FQHEResearch.StaticD05.Sector
