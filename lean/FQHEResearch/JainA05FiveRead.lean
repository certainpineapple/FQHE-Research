import FQHEResearch.JainA05DoublePair
import FQHEResearch.JainA05FiveChart
import Mathlib.Algebra.MvPolynomial.Funext

/-! Paper I, §10. Two derivative readouts agree exactly with
the restriction of the symmetric quotient after multiplying
by the spectator factors and the two factorials. -/

open MvPolynomial
namespace FQHEResearch.JainA05FiveRead
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02PhysicalDelta
open FQHEResearch.JainA05RowPermutation
open FQHEResearch.JainA05PairJet
open FQHEResearch.JainA05DoublePair
open FQHEResearch.JainA05FiveChart

abbrev Ring3 := RPoly 2 1
abbrev Index3 := Fin 2 ⊕ Fin 1

noncomputable def specialize (u v : ℂ) : Ring3 →+* P 0 :=
  eval₂Hom C (Sum.elim ![C u,C v] X)

theorem specialize_eq (u v : ℂ) (Q : P 4) :
    chargedPairSpecialize 1 v (chargedPairSpecialize 3 u Q) =
      specialize u v (rename double Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [specialize,chargedPairSpecialize_C]
  | add Q R hQ hR => rw [map_add,map_add,hQ,hR,map_add,map_add]
  | mul_X Q i hQ =>
    rw [map_mul,map_mul,hQ,map_mul,map_mul,rename_X]
    congr 1
    have ht : chargedPairSpecialize 1 v (X (2:Fin 3)) = X 0 :=
      chargedPairSpecialize_X_tail 1 v 0
    have ha : chargedPairSpecialize 3 u (X (2:Fin 5)) = X 0 :=
      chargedPairSpecialize_X_tail 3 u 0
    have hb : chargedPairSpecialize 3 u (X (3:Fin 5)) = X 1 :=
      chargedPairSpecialize_X_tail 3 u 1
    have hc : chargedPairSpecialize 3 u (X (4:Fin 5)) = X 2 :=
      chargedPairSpecialize_X_tail 3 u 2
    fin_cases i <;> simp [double,chargedPairSpecialize_X_zero,chargedPairSpecialize_X_one,
      chargedPairSpecialize_C,ha,hb,hc,ht,specialize]

theorem eval_specialize (x : Index3 → ℂ) (F : Ring3) :
    eval (fun i => x (.inr i))
      (specialize (x (.inl 0)) (x (.inl 1)) F) = eval x F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [specialize]
  | add F G hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X F i hf =>
    rw [map_mul,map_mul,hf,map_mul]
    congr 1
    cases i with
    | inl i => fin_cases i <;> simp [specialize]
    | inr t => simp [specialize]

theorem specialize_ext {F G : Ring3} (h : ∀ u v, specialize u v F = specialize u v G) :
    F = G := by
  apply MvPolynomial.funext
  intro x
  rw [← eval_specialize x,← eval_specialize x G,h]

theorem readTwo_divided (p : ℕ) (u v : ℂ) (Q : P 4) :
    readTwo p u v (Delta 4^(p-1)*Q) =
      (((p-1).factorial:ℂ)^2) • (lastInput (p-1) u v * specialize u v (rename double Q)) := by
  rw [readTwo,LinearMap.comp_apply,← charged_eq_Delta,chargedVandermonde_power_two_heads,
    mul_assoc,divided_jet,map_smul,map_mul,first_input,mul_assoc,divided_jet,map_mul,
    smul_smul,← pow_two,specialize_eq]
  rfl

noncomputable def lastFactor (k : ℕ) : Ring3 :=
  (X (.inl 1)-X (.inl 0))^(4*k)*((X (.inr 0)-X (.inl 0))*(X (.inr 0)-X (.inl 1)))^(2*k)

theorem lastFactor_ne (k : ℕ) : lastFactor k ≠ 0 := by
  unfold lastFactor
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (mul_ne_zero ?_ ?_))
  all_goals exact sub_ne_zero.mpr (MvPolynomial.X_injective.ne (by decide))

theorem specialize_last (k : ℕ) (u v : ℂ) :
    specialize u v (lastFactor k) = lastInput k u v := by
  simp [specialize,lastFactor,last_input]

theorem double_eq_iff (p : ℕ) (Q R : P 4) :
    rename double Q = rename double R ↔
    ∀ u v, readTwo p u v (Delta 4^(p-1)*Q) = readTwo p u v (Delta 4^(p-1)*R) := by
  constructor
  · intro he u v
    rw [readTwo_divided,readTwo_divided,he]
  · intro he
    apply mul_left_cancel₀ (lastFactor_ne (p-1))
    apply specialize_ext
    intro u v
    rw [map_mul,map_mul,specialize_last]
    have h := he u v
    rw [readTwo_divided,readTwo_divided] at h
    exact smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (Nat.factorial_ne_zero (p-1)) : ((p-1).factorial:ℂ) ≠ 0)) h

end FQHEResearch.JainA05FiveRead
