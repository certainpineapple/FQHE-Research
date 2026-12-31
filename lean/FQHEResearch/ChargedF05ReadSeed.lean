import FQHEResearch.ChargedF05Paired
import FQHEResearch.ChargedF06CandidateGrade

/-! W.G. Pair specialization of the symmetric polynomial and the
two divided jets of the full witness. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal OrderJump JainA05PairJet JainA05RowPermutation

variable {n p : ℕ}

def merge (n : ℕ) : P (n+4) →+* P n :=
  (chargedPairSpecialize (n+1) 1).comp (chargedPairSpecialize (n+3) 0)

theorem eval_merge (x : Fin (n+1) → ℝ) (f : P (n+4)) :
    value x (merge n f) = eval (fun i => (paired x i : ℂ)) f := by
  have he (i : Fin (n+5)) :
      value x (merge n (X i)) = eval (fun i => (paired x i : ℂ)) (X i) := by
    cases i using Fin.cases with
    | zero => simp [value,merge,chargedPairSpecialize_X_zero,chargedPairSpecialize_C,paired]
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        simp [value,merge,chargedPairSpecialize_X_one,chargedPairSpecialize_C,paired]
      | succ i =>
        simp only [value,merge,RingHom.comp_apply,chargedPairSpecialize_X_tail,eval_X]
        cases i using Fin.cases with
        | zero => simp [paired,chargedPairSpecialize_X_zero]
        | succ i =>
          cases i using Fin.cases with
          | zero => simp [paired,chargedPairSpecialize_X_one]
          | succ i =>
            rw [chargedPairSpecialize_X_tail,eval_X]
            rw [paired,dif_pos (by simp only [Fin.val_succ]; omega)]
            congr 2
  induction f using MvPolynomial.induction_on with
  | C c => simp [value,merge,chargedPairSpecialize_C]
  | add f g hf hg => simpa only [value,map_add] using congrArg₂ (·+·) hf hg
  | mul_X f i hf => simpa only [value,map_mul] using congrArg₂ (·*·) hf (he i)

theorem merge_pos {x : Fin (n+1) → ℝ} (hx : x ∈ chamber (n+1)) :
    realPos (value x (merge n (symSeed (n+2)))) := by
  rw [eval_merge,symSeed,map_sum]
  refine ⟨∑ σ : Perm (Fin (n+5)), realSeed (n+2) (paired x ∘ σ),?_,?_⟩
  · obtain ⟨σ,hσ⟩ := good_seed hx
    exact Finset.sum_pos' (fun τ _ => mul_nonneg (sq_nonneg _)
      ((even_two_mul (n+2)).pow_nonneg _)) ⟨σ,Finset.mem_univ _,hσ⟩
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [eval_rename,← eval_seed]
    rfl

theorem read_seed (p : ℕ) (G : P (n+4)) :
    readPairs p (chargedVandermonde^(p-1) * G) =
      ((p-1).factorial : ℂ) • ((p-1).factorial : ℂ) •
        (input (p-1) * merge n G) := by
  rw [readPairs,LinearMap.comp_apply,chargedVandermonde_power_two_heads (p-1) (n+3),
    mul_assoc,divided_jet,map_smul,map_mul,first_input,mul_assoc,divided_jet,map_mul,
    last_input]
  rfl

theorem omega_target (l p : ℕ) :
    IsHomogeneous (OrderJump.omega l p) (target p (l+3)) := by
  have he : target p (l+3) = (l+3).choose 2*(p-1)+((l+1).choose 2*2+2*l) := by
    rw [target,Nat.add_sub_cancel,mul_comm (p-1),Nat.choose_two_right (l+1),
      ← Finset.sum_range_id,Finset.sum_range_id_mul_two,Nat.add_sub_cancel]
    ring
  rw [he]
  exact omega_grade l p

end FQHEResearch.OrbitalWindow
