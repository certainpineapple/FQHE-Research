import FQHEResearch.ChargedB09K01Bridge
import FQHEResearch.JainK01Translation
import FQHEResearch.JainK01LowerRows
import FQHEResearch.JainK01Singlet

/-! Reuse the already-general coefficient-array rotation theorems
from JainK01. Only agreement on the actual degree-14 Jastrow exponents
is needed; we do not assert a false equality of unbounded row matrices. -/
namespace FQHEResearch.ChargedB09
open MvPolynomial Function
open JainK01Tensor JainK01Derivative JainK01LowerRows JainK01Lower
open JainK01Translation JainA05RowPermutation
open JainA02GlobalRaise JainA02RelativeIdeal JainA02PhysicalDelta

theorem applyRows_delta_cap_congr (A B : Fin 8 → MatrixRow)
    (h : ∀ i t e, t < 15 → A i t e = B i t e) :
    applyRows A (Delta 7 ^ 2) = applyRows B (Delta 7 ^ 2) := by
  rw [← charged_eq_Delta,chargedVandermonde_power_expansion 2 8]
  funext x
  simp only [map_sum,Finset.sum_apply,chargedExponentMonomial,apply_monomial]
  apply Finset.sum_congr rfl
  intro π _
  have hp : (∏ i : Fin 8, A i (chargedExponentVector (chargedPowerInputExponent π) i) (x i)) =
      ∏ i : Fin 8, B i (chargedExponentVector (chargedPowerInputExponent π) i) (x i) := by
    apply Finset.prod_congr rfl
    intro i _
    have he : chargedExponentVector (chargedPowerInputExponent π) i =
        (Promotion.input (p:=2) (q:=7) π i).val :=
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (chargedPowerInputExponent π)) i
    rw [he]
    exact h i _ _ (Promotion.input (p:=2) (q:=7) π i).isLt
  rw [hp]

theorem bracket_orbital_cap (l i t e : ℕ) (hl : l ≤ 14)
    (hi : i < 4+2*l) (ht : t < 15) :
    bracket (extendOp (orbital l i).op) t e =
      (i:ℂ)*extendOp (orbital l (i-1)).op t e := by
  unfold bracket
  simpa only [Nat.cast_add,Nat.cast_one] using orbital_commUp l i t e hl hi ht

theorem lowerBracket_orbital_cap (l i t e : ℕ) (hl : l ≤ 14)
    (hi : i < 4+2*l) (ht : t < 15) :
    lowerBracket 17 14 (extendOp (orbital l i).op) t e =
      ((3+2*l-i : ℕ):ℂ)*extendOp (orbital l (i+1)).op t e := by
  by_cases he : e ≤ 18
  · unfold lowerBracket gain
    have ht' : t ≤ 14 := by omega
    rw [← Nat.cast_sub ht']
    have he' : ((17:ℕ):ℂ)+1-(e:ℂ) = ((18-e : ℕ):ℂ) := by rw [Nat.cast_sub he]; norm_num
    rw [he']
    by_cases hz : e=0 <;>
      simpa only [hz,if_pos,if_neg,zero_mul,mul_zero] using orbital_commDown l i t e hl hi ht
  · have h1 : ¬ e < 18 := by omega
    have h2 : ¬ e-1 < 18 := by omega
    simp [lowerBracket,extendOp,h1,h2]

/-- The actual one-particle raising commutator, promoted to the full
physical Slater polynomial by the existing arbitrary-row tensor rule. -/
theorem slater_raise_orbitals (L I : Fin 8 → ℕ) (hl : ∀ i, L i ≤ 14)
    (hi : ∀ i, I i < 4+2*L i) :
    globalRaise (Promotion.slater (q:=7) (m:=3) 2 (fun i => (orbital (L i) (I i)).op)) =
      ∑ i : Fin 8, (I i:ℂ) • Promotion.slater (q:=7) (m:=3) 2
        (update (fun j => (orbital (L j) (I j)).op) i (orbital (L i) (I i-1)).op) := by
  let W : Fin 8 → Operator := fun i => (orbital (L i) (I i)).op
  let A : Fin 8 → MatrixRow := extendOp ∘ W
  apply coordinates_inj 7
  rw [← total_coordinates,slater_K01_coordinates]
  change total 7 (JainK01Alternant.slater A (Delta 7 ^ 2)) = _
  rw [JainK01Alternant.slater_alt (by decide : 1 ≤ 2),total_alt,ordered_total,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,slater_K01_coordinates]
  let R := extendOp (orbital (L i) (I i-1)).op
  have he : applyRows (update A i (bracket (A i))) (Delta 7^2) =
      applyRows (update A i ((I i:ℂ) • R)) (Delta 7^2) := by
    apply applyRows_delta_cap_congr
    intro j t e ht
    by_cases hj : j=i
    · subst j
      rw [update_self,update_self]
      exact bracket_orbital_cap (L i) (I i) t e (hl i) (hi i) ht
    · rw [update_of_ne hj,update_of_ne hj]
  rw [he]
  change JainK01Alternant.alt 7 2
    ((JainK01Tensor.tensor (Delta 7^2)) (update A i ((I i:ℂ) • R))) = _
  rw [MultilinearMap.map_update_smul,map_smul]
  congr 1
  change JainK01Alternant.alt 7 2 (applyRows (update A i R) (Delta 7^2)) = _
  rw [← JainK01Alternant.slater_alt (by decide : 1 ≤ 2)]
  have hR : update A i R = extendOp ∘ update W i (orbital (L i) (I i-1)).op := by
    funext j
    by_cases hj : j=i
    · subst j; simp [A,W,R]
    · simp [A,W,R,hj,Function.comp_apply]
  rw [hR]

/-- The true lowering generator with physical flux 17; the Jastrow
factor carries flux 14 and is annihilated by its own lowering action. -/
theorem slater_lower_orbitals (L I : Fin 8 → ℕ) (hl : ∀ i, L i ≤ 14)
    (hi : ∀ i, I i < 4+2*L i) :
    clusterLower 17 Finset.univ (Promotion.slater (q:=7) (m:=3) 2 (fun i => (orbital (L i) (I i)).op)) =
      ∑ i : Fin 8, ((3+2*L i-I i : ℕ):ℂ) • Promotion.slater (q:=7) (m:=3) 2
        (update (fun j => (orbital (L j) (I j)).op) i (orbital (L i) (I i+1)).op) := by
  let W : Fin 8 → Operator := fun i => (orbital (L i) (I i)).op
  let A : Fin 8 → MatrixRow := extendOp ∘ W
  have hz : clusterLower 14 Finset.univ (Delta 7 ^ 2) = 0 :=
    congrArg Subtype.val (JainK01Singlet.jastrow_singlet 7 2).2.2
  apply coordinates_inj 7
  rw [← lower_coordinates,slater_K01_coordinates]
  change lower 7 17 (JainK01Alternant.slater A (Delta 7^2)) = _
  rw [JainK01Alternant.slater_alt (by decide : 1 ≤ 2),lower_alt,lower_apply 17 14,hz,
    map_zero,zero_add,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,slater_K01_coordinates]
  let R := extendOp (orbital (L i) (I i+1)).op
  let c : ℂ := ((3+2*L i-I i : ℕ):ℂ)
  have he : applyRows (update A i (lowerBracket 17 14 (A i))) (Delta 7^2) =
      applyRows (update A i (c • R)) (Delta 7^2) := by
    apply applyRows_delta_cap_congr
    intro j t e ht
    by_cases hj : j=i
    · subst j
      rw [update_self,update_self]
      exact lowerBracket_orbital_cap (L i) (I i) t e (hl i) (hi i) ht
    · rw [update_of_ne hj,update_of_ne hj]
  rw [he]
  change JainK01Alternant.alt 7 2 ((JainK01Tensor.tensor (Delta 7^2)) (update A i (c • R))) = _
  rw [MultilinearMap.map_update_smul,map_smul]
  congr 1
  change JainK01Alternant.alt 7 2 (applyRows (update A i R) (Delta 7^2)) = _
  rw [← JainK01Alternant.slater_alt (by decide : 1 ≤ 2)]
  have hR : update A i R = extendOp ∘ update W i (orbital (L i) (I i+1)).op := by
    funext j
    by_cases hj : j=i
    · subst j; simp [A,W,R]
    · simp [A,W,R,hj,Function.comp_apply]
  rw [hR]

end FQHEResearch.ChargedB09
