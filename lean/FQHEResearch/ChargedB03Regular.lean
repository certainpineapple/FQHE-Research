import FQHEResearch.ChargedB03Denominator

/-! Remove a single collision from the product of interpolation
denominators. The regular factors agree after the collision. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02CompactEq14 JainA02Eq15Product

variable {k s : ℕ} {i j : Fin k}

noncomputable def regular (i j r : Fin k) : Centers k :=
  if r = i ∨ r = j then nodes r ((Finset.univ.erase i).erase j) else weight r

theorem weight_regular (hij : i ≠ j) (r : Fin k) :
    weight r = (X i - X j)^(if r = i then 1 else 0) *
      (X j - X i)^(if r = j then 1 else 0) * regular i j r := by
  by_cases hi : r = i
  · subst r
    simp only [regular,if_true,true_or,if_neg hij,pow_one,pow_zero,mul_one,weight,nodes]
    exact (Finset.mul_prod_erase _ _ (by simp [hij.symm])).symm
  by_cases hj : r = j
  · subst r
    simp only [regular,if_true,or_true,if_neg hi,pow_one,pow_zero,one_mul,weight,nodes]
    rw [Finset.erase_right_comm]
    exact (Finset.mul_prod_erase _ _ (by simp [hij])).symm
  simp [regular,hi,hj]

theorem regular_ne (i j r : Fin k) :
    rename (collapseAny j i) (regular i j r) ≠ 0 := by
  unfold regular
  split
  · rename_i h
    rw [nodes,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    obtain ⟨xj,xi⟩ := Finset.mem_erase.mp hx
    have hxi := (Finset.mem_erase.mp xi).1
    rw [map_sub,rename_X,rename_X]
    apply (generic_diff_prime _ _ _).ne_zero
    rcases h with rfl|rfl <;> simp [collapseAny,hxi,xj]
  · rename_i h
    rw [weight,nodes,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    have hxr := (Finset.mem_erase.mp hx).1
    rw [map_sub,rename_X,rename_X]
    apply (generic_diff_prime _ _ _).ne_zero
    simp only [collapseAny]
    split_ifs <;> simp_all [ne_comm]

theorem regular_diag (i j : Fin k) :
    rename (collapseAny j i) (regular i j i) =
    rename (collapseAny j i) (regular i j j) := by
  simp [regular,nodes,collapseAny]

noncomputable def rest (i j : Fin k) (a : Fin s → Fin k) : Centers k :=
  ∏ t, regular i j (a t)

theorem denom_rest (hij : i ≠ j) (a : Fin s → Fin k) :
    denom a = ((X i-X j)^occ a i * (X j-X i)^occ a j) * rest i j a := by
  simp only [denom,weight_regular hij,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,occ,marks,Finset.card_filter,rest]

theorem rest_ne (i j : Fin k) (a : Fin s → Fin k) :
    rename (collapseAny j i) (rest i j a) ≠ 0 := by
  rw [rest,map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => regular_ne _ _ _)

theorem rest_move {a : Fin s → Fin k} {t : Fin s} (ht : a t = i) (j : Fin k) :
    rename (collapseAny j i) (rest i j (Function.update a t j)) =
    rename (collapseAny j i) (rest i j a) := by
  rw [rest,rest,map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro u _
  by_cases h : u = t
  · rw [h,Function.update_self,ht,regular_diag]
  rw [Function.update_of_ne h]

end FQHEResearch.SingleHole
