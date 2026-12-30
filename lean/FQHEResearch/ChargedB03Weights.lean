import FQHEResearch.ChargedB03PlacementExt

/-! B.23–24. Clearing the Lagrange denominators gives a sharp
coordinate budget for each marked center, including unmarked ones. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02CollapseDegree JainA02Eq15Degree

abbrev Centers (k : ℕ) := MvPolynomial (Fin k) ℂ

variable {k s h : ℕ} {T : RPoly k s}

noncomputable def weight (i : Fin k) : Centers k := nodes i (Finset.univ.erase i)

noncomputable def denom (a : Fin s → Fin k) : Centers k := ∏ t, weight (a t)

theorem weight_ne (i : Fin k) : weight i ≠ 0 := nodes_ne (Finset.not_mem_erase _ _)

theorem denom_ne (a : Fin s → Fin k) : denom a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => weight_ne _

theorem weight_perm (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    rename σ (weight i) = weight (σ i) := by
  simp only [weight,nodes,map_prod,map_sub,rename_X]
  apply Finset.prod_bij (fun j _ => σ j)
  · intro j hj
    simp only [Finset.mem_erase,ne_eq,Finset.mem_univ,and_true] at *
    exact σ.injective.ne hj
  · exact fun _ _ _ _ h => σ.injective h
  · intro j hj
    obtain ⟨l,rfl⟩ := σ.surjective j
    exact ⟨l,by simpa using hj,rfl⟩
  · intros; rfl

theorem denom_perm (σ : Equiv.Perm (Fin k)) (a : Fin s → Fin k) :
    rename σ (denom a) = denom (σ ∘ a) := by simp [denom,weight_perm]

theorem weight_degree (i j : Fin k) :
    degreeOf i (weight j) = if j = i then k-1 else 1 := by
  rw [weight,nodes_degree _ (Finset.not_mem_erase _ _)]
  by_cases e : j = i
  · simp [e]
  simp [e,Ne.symm e]

theorem denom_degree (i : Fin k) (a : Fin s → Fin k) :
    degreeOf i (denom a) + marks a Finset.univ i = marks a Finset.univ i * (k-1) + s := by
  have aux (A : Finset (Fin s)) : degreeOf i (∏ t ∈ A, weight (a t)) +
      marks a A i = marks a A i * (k-1) + A.card := by
    induction A using Finset.induction_on with
    | empty =>
      simp [marks]
      rw [← map_one (C : ℂ →+* Centers k),degreeOf_C]
    | @insert t A ht ih =>
      rw [Finset.prod_insert ht,generic_degree_mul _ _ _ (weight_ne _)
        (Finset.prod_ne_zero_iff.mpr (fun _ _ => weight_ne _)),weight_degree,
        Finset.card_insert_of_not_mem ht]
      unfold marks at *
      rw [Finset.filter_insert]
      by_cases he : a t = i
      · rw [if_pos he,if_pos he,Finset.card_insert_of_not_mem (by simp [ht]),add_mul,one_mul]
        omega
      rw [if_neg he,if_neg he]
      omega
  simpa [denom] using aux Finset.univ

theorem Layer.place_degree (L : Layer h T) (a : Fin s → Fin k) (i : Fin k) :
    degreeOf i (place a T) ≤ (2*h+2) + marks a Finset.univ i * (k-h-1) := by
  let B : Fin k ⊕ Fin s → ℕ := Sum.elim (fun _ => 2*h+2) (fun _ => k-h-1)
  have hb (j) : degreeOf j T ≤ B j := by
    cases j with
    | inl j => exact L.center j
    | inr t => have := L.single t; change _ ≤ k-h-1; omega
  apply (collapse_degree_bound (Sum.elim id a) T B hb i).trans
  rw [Finset.sum_filter,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,id_eq,B]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  exact le_refl _

theorem Layer.budget (L : Layer h T) {a : Fin s → Fin k} {D : Centers k}
    (he : place a T = denom a * D) (hn : D ≠ 0) (i : Fin k) :
    degreeOf i D + marks a Finset.univ i * h ≤ 1 + marks a Finset.univ i := by
  have hb := L.place_degree a i
  rw [he,generic_degree_mul _ _ _ (denom_ne _) hn] at hb
  have hs := L.count
  have hk := L.single ⟨0,by omega⟩
  have hm := congrArg (fun x => marks a Finset.univ i * x)
    (show k-1 = k-h-1+h by omega)
  dsimp only at hm
  rw [mul_add] at hm
  have hd := denom_degree i a
  omega

end FQHEResearch.SingleHole
