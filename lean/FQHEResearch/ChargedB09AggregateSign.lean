import FQHEResearch.ChargedB09TripleReindex
import Mathlib.LinearAlgebra.Vandermonde

/-! Aggregate inversion parity via a genuine Vandermonde determinant,
not enumeration of 8! permutations. -/
namespace FQHEResearch.ChargedB09
open Equiv Equiv.Perm
open scoped BigOperators

def polarity (x : ℤ) : ℤ := if x < 0 then -1 else 1

theorem polarity_mul {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    polarity (x*y) = polarity x * polarity y := by
  by_cases h : x < 0
  · by_cases g : y < 0
    · simp [polarity,h,g,not_lt.mpr (mul_pos_of_neg_of_neg h g).le]
    · have hy' : 0 < y := by omega
      simp [polarity,h,g,mul_neg_of_neg_of_pos h hy']
  · have hx' : 0 < x := by omega
    by_cases g : y < 0
    · simp [polarity,h,g,mul_neg_of_pos_of_neg hx' g]
    · have hy' : 0 < y := by omega
      simp [polarity,h,g,not_lt.mpr (mul_pos hx' hy').le]

theorem polarity_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    polarity (∏ i ∈ s, f i) = ∏ i ∈ s, polarity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polarity]
  | @insert i s hi ih =>
    have hrest : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,
      polarity_mul (hf i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr hrest),ih hrest]

def pairDifference (z : Fin 8 → ℤ) (i j : Fin 8) : ℤ :=
  if i < j then z j-z i else 1

theorem vandermonde_pair_prod (z : Fin 8 → ℤ) :
    (Matrix.vandermonde z).det = ∏ i : Fin 8, ∏ j : Fin 8, pairDifference z i j := by
  rw [Matrix.det_vandermonde]
  apply Finset.prod_congr rfl
  intro i _
  have he : (Finset.univ : Finset (Fin 8)).filter (fun j=>i<j)=Finset.Ioi i := by
    ext j
    simp
  rw [←he,Finset.prod_filter] <;> rfl

def inversionProduct (π : Equiv.Perm (Fin 8)) : ℤ :=
  ∏ i : Fin 8, ∏ j : Fin 8, if i < j then signBit (decide (π j < π i)) else 1

theorem pairDifference_ne (π : Equiv.Perm (Fin 8)) (i j : Fin 8) :
    pairDifference (fun k => ((π k).val:ℤ)) i j ≠ 0 := by
  unfold pairDifference
  split
  · next h =>
    have hne : π j ≠ π i := fun he => h.ne ((π.injective he).symm)
    have hv : (π j).val ≠ (π i).val := fun he => hne (Fin.ext he)
    change ((π j).val:ℤ) - ((π i).val:ℤ) ≠ 0
    exact sub_ne_zero.mpr (by exact_mod_cast hv)
  · exact one_ne_zero

theorem pairDifference_polarity (π : Equiv.Perm (Fin 8)) (i j : Fin 8) :
    polarity (pairDifference (fun k => ((π k).val:ℤ)) i j) =
      if i < j then signBit (decide (π j < π i)) else 1 := by
  by_cases h : i < j
  · have he : ((π j).val:ℤ)-(π i).val < 0 ↔ π j < π i := by
      rw [Fin.lt_iff_val_lt_val]
      omega
    by_cases hp : π j < π i
    · simp [pairDifference,h,polarity,signBit,hp,he.mpr hp]
    · have hn : ¬ ((π j).val:ℤ)-(π i).val < 0 := fun hn => hp (he.mp hn)
      simp [pairDifference,h,polarity,signBit,hp,hn]
  · simp [pairDifference,h,polarity]

theorem inversionProduct_eq_sign (π : Equiv.Perm (Fin 8)) :
    inversionProduct π = ((Equiv.Perm.sign π : ℤ)) := by
  let z : Fin 8 → ℤ := fun i => i.val
  have hd : (Matrix.vandermonde (z ∘ π)).det =
      ((Equiv.Perm.sign π : ℤ)) * (Matrix.vandermonde z).det := by
    have he : Matrix.vandermonde (z ∘ π) =
        (Matrix.vandermonde z).submatrix π id := by
      ext i j
      simp [Matrix.vandermonde_apply,Function.comp_apply]
    rw [he,Matrix.det_permute]
    congr 1
  have hpos : 0 < (Matrix.vandermonde z).det := by
    rw [vandermonde_pair_prod]
    apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    unfold pairDifference
    split
    · next h =>
      have hh : i.val < j.val := Fin.lt_iff_val_lt_val.mp h
      dsimp [z]
      omega
    · norm_num
  have hl : polarity (Matrix.vandermonde (z ∘ π)).det = inversionProduct π := by
    rw [vandermonde_pair_prod]
    change polarity (∏ i : Fin 8, ∏ j : Fin 8, pairDifference (fun k => ((π k).val:ℤ)) i j) = _
    rw [polarity_prod _ _ (fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => pairDifference_ne π i j)]
    unfold inversionProduct
    apply Finset.prod_congr rfl
    intro i _
    rw [polarity_prod _ _ (fun j _ => pairDifference_ne π i j)]
    exact Finset.prod_congr rfl fun j _ => pairDifference_polarity π i j
  have hsg : ((Equiv.Perm.sign π : ℤ)) ≠ 0 := Units.ne_zero _
  have hs : polarity ((Equiv.Perm.sign π : ℤ)) = ((Equiv.Perm.sign π : ℤ)) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> rw [h] <;> decide
  have hz : polarity (Matrix.vandermonde z).det = 1 :=
    if_neg (not_lt.mpr hpos.le)
  rw [hd,polarity_mul hsg (ne_of_gt hpos),hs,hz,mul_one] at hl
  exact hl.symm

def tripleInversionProduct (R : Fin 8 → ℕ) (v : ThreePerm) : ℤ :=
  ∏ i : Fin 8, ∏ j : Fin 8, if i < j then
    signBit (parityBit (tripleMask R (permAssignments v) i)
      (tripleMask R (permAssignments v) j)) else 1

theorem tripleInversionProduct_eq_sign {R : Fin 8 → ℕ}
    (hR : StrictMono R) (hbound : ∀ i, R i < 22) (v : ThreePerm) :
    tripleInversionProduct R v =
      ((Equiv.Perm.sign v.1 : ℤ)) * ((Equiv.Perm.sign v.2.1 : ℤ)) *
      ((Equiv.Perm.sign v.2.2 : ℤ)) := by
  rw [← inversionProduct_eq_sign v.1,← inversionProduct_eq_sign v.2.1,
    ← inversionProduct_eq_sign v.2.2]
  unfold tripleInversionProduct inversionProduct
  simp only [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  by_cases h : i < j
  · simp only [if_pos h]
    exact triple_pair_sign hR hbound v i j
  · simp [h]

end FQHEResearch.ChargedB09
