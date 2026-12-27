import FQHEResearch.ChargedB01PowerTwoCopy
import FQHEResearch.ChargedResidueHeadRow

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedPowerResidueLocalRow_mul_independent {n : ℕ} (κ c₀ : ℂ)
    (W N : Polynomial ℂ) (i : Fin (n+1)) (b : Fin 2)
    (K H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)
    (hx : chargedPartial (chargedDoubleSlot (n+1) i 0) K=0)
    (hy : chargedPartial (chargedDoubleSlot (n+1) i 1) K=0) :
    (chargedPowerResidueLocalRow κ c₀ W N i b (K*H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)= @Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance K (chargedPowerResidueLocalRow κ c₀ W N i b H) := by
  classical
  let x : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 0
  let y : Fin (chargedDoubleDim n+1+1) := chargedDoubleSlot (n+1) i 1
  have hx' : chargedPartial x K=0 := hx
  have hy' : chargedPartial y K=0 := hy
  have hm (P : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
      chargedPowerClearedMixed c₀ x y (chargedLiftRow x W) (chargedLiftRow x N) (K*P) =
        K*chargedPowerClearedMixed c₀ x y (chargedLiftRow x W) (chargedLiftRow x N) P := by
    simp only [chargedPowerClearedMixed,chargedPartial_mul,hx',hy',zero_mul,zero_add]
    ring
  by_cases hb : b=0
  · simp only [chargedPowerResidueLocalRow,if_pos hb]
    change MvPolynomial.C κ*chargedLiftRow x W*(K*H)+
      chargedPowerClearedMixed c₀ x y _ _ (-(MvPolynomial.X x)*(K*H)) =
      K*(MvPolynomial.C κ*chargedLiftRow x W*H+
        chargedPowerClearedMixed c₀ x y _ _ (-(MvPolynomial.X x)*H))
    rw [show -(MvPolynomial.X x)*(K*H)=K*(-(MvPolynomial.X x)*H) by ring,hm]
    ring
  · simpa only [chargedPowerResidueLocalRow,if_neg hb] using hm H


theorem chargedPowerResidueRows_mul_independent {n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (K H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ)
    (hK : ∀ i∈l,∀ b : Fin 2,chargedPartial (chargedDoubleSlot (n+1) i b) K=0) :
    chargedPowerResidueRows κ c₀ W N ε l (K*H)=
      @Mul.mul (MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) inferInstance
        K (chargedPowerResidueRows κ c₀ W N ε l H) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have htail : ∀ j∈l,∀ b : Fin 2,chargedPartial (chargedDoubleSlot (n+1) j b) K=0 :=
      fun j hj b=>hK j (List.mem_cons_of_mem _ hj) b
    simp only [chargedPowerResidueRows,ih htail]
    exact chargedPowerResidueLocalRow_mul_independent κ c₀ W N i (ε i) K _
      (hK i List.mem_cons_self 0) (hK i List.mem_cons_self 1)
theorem chargedPowerResidueLocalRow_add {n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (i : Fin (n+1)) (b : Fin 2)
    (H K : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedPowerResidueLocalRow κ c₀ W N i b (H+K)=
      chargedPowerResidueLocalRow κ c₀ W N i b H+chargedPowerResidueLocalRow κ c₀ W N i b K := by
  classical
  by_cases h : b=0 <;>
    simp only [chargedPowerResidueLocalRow,h,if_true,if_false,chargedPowerClearedMixed,
      mul_add,chargedPartial_add] <;> ring

theorem chargedPowerResidueRows_add {n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H K : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedPowerResidueRows κ c₀ W N ε l (H+K)=
      chargedPowerResidueRows κ c₀ W N ε l H+chargedPowerResidueRows κ c₀ W N ε l K := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedPowerResidueRows,ih,chargedPowerResidueLocalRow_add]

theorem chargedPowerResidueRows_C_mul {n : ℕ} (κ c₀ c : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedPowerResidueRows κ c₀ W N ε l (MvPolynomial.C c*H)=
      MvPolynomial.C c*(chargedPowerResidueRows κ c₀ W N ε l H : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) := by
  apply chargedPowerResidueRows_mul_independent
  intro j hj b
  exact chargedPartial_C _ c

theorem chargedPowerResidueRows_sub {n : ℕ} (κ c₀ : ℂ) (W N : ℂ[X])
    (ε : Fin (n+1)→Fin 2) (l : List (Fin (n+1)))
    (H K : MvPolynomial (Fin (chargedDoubleDim n+1+1)) ℂ) :
    chargedPowerResidueRows κ c₀ W N ε l (H-K)=
      chargedPowerResidueRows κ c₀ W N ε l H-chargedPowerResidueRows κ c₀ W N ε l K := by
  apply eq_sub_of_add_eq
  rw [←chargedPowerResidueRows_add,sub_add_cancel]


end FQHEResearch
