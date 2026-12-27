import FQHEResearch.JainA05SingleLiftFactors
import FQHEResearch.JainA05FiveRead

/-! Derivative readout on a single pair and its exact relation to
the symbolic restriction of the symmetric quotient. -/

open MvPolynomial
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA02PhysicalDelta
open JainA05FiveChart JainA05RowPermutation JainA05PairJet

noncomputable def atCenter (w : ℂ) : Chart →+* P 2 :=
  eval₂Hom C (Sum.elim (fun _ => C w) X)

theorem atCenter_single (w : ℂ) (Q : P 4) :
    chargedPairSpecialize 3 w Q = atCenter w (rename single Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [chargedPairSpecialize_C,atCenter]
  | add F G hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X F i hf =>
    rw [map_mul,map_mul,hf,map_mul,rename_X]
    congr 1
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · rw [chargedPairSpecialize_X_zero]; simp [atCenter,single]
    · rw [Fin.succ_zero_eq_one,chargedPairSpecialize_X_one]; simp [atCenter,single]
    · rw [chargedPairSpecialize_X_tail,single_tail]; simp [atCenter]

theorem eval_atCenter (x : Index → ℂ) (F : Chart) :
    eval (fun i => x (.inr i)) (atCenter (x (.inl 0)) F) = eval x F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [atCenter]
  | add F G hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X F i hf =>
    rw [map_mul,map_mul,hf,map_mul]
    congr 1
    rcases i with i|i
    · rw [Subsingleton.elim i 0]; simp [atCenter]
    · simp [atCenter]

theorem atCenter_ext {F G : Chart} (he : ∀ w, atCenter w F = atCenter w G) : F = G := by
  apply MvPolynomial.funext
  intro x
  rw [← eval_atCenter x,← eval_atCenter x G,he]

noncomputable def input (p : ℕ) (w : ℂ) : P 2 :=
  (∏ i, (X i-C w)^(2*p)) * Delta 2^p

theorem input_ne (p : ℕ) (w : ℂ) : input p w ≠ 0 := by
  apply mul_ne_zero _ (pow_ne_zero p (Delta_ne 2))
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply pow_ne_zero
  intro he
  have H := congrArg (coeff (Finsupp.single i 1)) (sub_eq_zero.mp he)
  have hn : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single i 1 := by
    intro h
    simpa using DFunLike.congr_fun h i
  simp [hn] at H

theorem read_divided (p : ℕ) (w : ℂ) (Q : P 4) :
    chargedPowerPairReduction p 3 w (Delta 4^(p-1)*Q) =
      ((p-1).factorial:ℂ) • (input (p-1) w * atCenter w (rename single Q)) := by
  rw [← charged_eq_Delta,chargedVandermonde_power_two_heads,mul_assoc,divided_jet,
    map_mul,chargedPowerPairSpecialize_spectator,atCenter_single]
  unfold input
  rw [charged_eq_Delta]

theorem single_eq_iff (p : ℕ) (Q R : P 4) :
    rename single Q = rename single R ↔ ∀ w, chargedPowerPairReduction p 3 w (Delta 4^(p-1)*Q) =
      chargedPowerPairReduction p 3 w (Delta 4^(p-1)*R) := by
  constructor
  · intro h w; rw [read_divided,read_divided,h]
  · intro h
    apply atCenter_ext
    intro w
    specialize h w
    rw [read_divided,read_divided] at h
    exact mul_left_cancel₀ (input_ne _ _) (smul_right_injective _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p-1)) : ((p-1).factorial:ℂ) ≠ 0) h)

end FQHEResearch.JainA05SingleLift
