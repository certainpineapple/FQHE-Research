import FQHEResearch.JainA05PairSum

/-! Paper I, §10. Two successive contractions on five particles
leave a single differential column. The result is an ordinary
determinant over the one-variable polynomial ring. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05DoublePair
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA05LocalRows
open FQHEResearch.JainA05RowSweep
open FQHEResearch.JainA05PairJet
open FQHEResearch.JainA05PairSweep
open FQHEResearch.JainA05PairSum

variable {p : ℕ}

noncomputable def readTwo (p : ℕ) (u v : ℂ) : P 4 →ₗ[ℂ] P 0 :=
  (chargedPowerPairReduction p 1 v).comp (chargedPowerPairReduction p 3 u)

noncomputable def cross (p : ℕ) (u : ℂ) : P 2 :=
  ∏ i : Fin 3, (X i - C u)^(2*p)

noncomputable def lastInput (p : ℕ) (u v : ℂ) : P 0 :=
  chargedPairSpecialize 1 v (chargedPowerPairSpectator p 1 * cross p u)

theorem first_input (p : ℕ) (u : ℂ) :
    chargedPairSpecialize 3 u (chargedPowerPairSpectator p 3) =
      chargedDifference 0 1 ^ p * (chargedPowerPairSpectator p 1 * cross p u) := by
  rw [chargedPowerPairSpecialize_spectator,chargedVandermonde_power_two_heads p 1]
  unfold cross
  ring

theorem last_input (p : ℕ) (u v : ℂ) :
    lastInput p u v = C ((v-u)^(4*p)) *
      ((X 0-C u)*(X 0-C v))^(2*p) := by
  rw [lastInput,map_mul,chargedPowerPairSpecialize_spectator]
  have h1 : (chargedVandermonde : P 0) = 1 := by
    unfold chargedVandermonde
    apply Finset.prod_eq_one
    intro e he
    have := (Finset.mem_filter.mp he).2
    omega
  have ht : chargedPairSpecialize 1 v (X (2:Fin 3)) = X 0 :=
    chargedPairSpecialize_X_tail 1 v 0
  rw [h1,one_pow,mul_one]
  simp only [cross,Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.succ_zero_eq_one,
    mul_one,map_mul,map_pow,map_sub,chargedPairSpecialize_X_zero,chargedPairSpecialize_X_one,
    chargedPairSpecialize_C,show (1:Fin 2).succ = (2:Fin 3) from rfl,ht,mul_pow]
  rw [show 4*p = 2*p+2*p by omega,pow_add]
  ring

noncomputable def jetMatrix (p : ℕ) (u v : ℂ) (R : Fin 5 → Row) : Matrix (Fin 5) (Fin 5) (P 0) :=
  Matrix.of fun i => ![C (left p u (R i)), C (right u (R i)),
    C (left p v (R i)), C (right v (R i)), localRow (R i) 0 (lastInput p u v)]

theorem weight_swap (p : ℕ) (u : ℂ) (R : Fin 5 → Row) (σ : Perm (Fin 5)) :
    weight p u R (σ * swap 2 3) = -weight p u R σ := by
  rw [weight,weight,signC_swap _ (by decide)]
  simp only [Perm.mul_apply,swap_apply_of_ne_of_ne (show (0:Fin 5) ≠ 2 by decide)
    (show (0:Fin 5) ≠ 3 by decide),swap_apply_of_ne_of_ne (show (1:Fin 5) ≠ 2 by decide)
    (show (1:Fin 5) ≠ 3 by decide),neg_mul]

theorem tail_swap (R : Fin 5 → Row) (σ : Perm (Fin 5)) :
    tail (R ∘ (σ * swap (2:Fin 5) 3 : Perm (Fin 5))) = tail (R ∘ σ) ∘ swap 0 1 := by
  funext i
  have he : swap (2:Fin 5) 3 i.succ.succ = (swap 0 1 i).succ.succ := by
    fin_cases i <;> decide
  simp only [tail,Function.comp_apply,Perm.mul_apply,he]

theorem det_term (p : ℕ) (u v : ℂ) (R : Fin 5 → Row) (σ : Perm (Fin 5)) :
    (weight p u R σ * left p v (tail (R ∘ σ) 0) * right v (tail (R ∘ σ) 1)) •
      sweepRows (lastInput p u v) (tail (tail (R ∘ σ))) =
    ((Perm.sign σ : ℤ) : P 0) * ∏ i, jetMatrix p u v R (σ i) i := by
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one,weight,signC,map_mul,map_intCast]
  change (((((Perm.sign σ : ℤ):P 0) * C (left p u (R (σ 0)))) * C (right u (R (σ 1)))) *
    C (left p v (R (σ 2))) * C (right v (R (σ 3)))) * localRow (R (σ 4)) 0 (lastInput p u v)
    = _ * (C (left p u (R (σ 0))) * (C (right u (R (σ 1))) *
      (C (left p v (R (σ 2))) * (C (right v (R (σ 3))) *
        localRow (R (σ 4)) 0 (lastInput p u v)))))
  ring

theorem readTwo_det (hp : 1 ≤ p) (u v : ℂ) (R : Fin 5 → Row) :
    readTwo p u v (localDet p R) =
      (chargedPowerPairScalar p 1)^2 • (jetMatrix p u v R).det := by
  rw [readTwo,LinearMap.comp_apply,first_pair hp,map_smul,first_input]
  rw [contract hp v _ (Equiv.mulRight (swap (2:Fin 5) 3)) (weight p u R)
    (fun σ => tail (R ∘ σ)) (weight_swap p u R) (tail_swap R)]
  rw [smul_smul,← pow_two,Matrix.det_apply']
  congr 1
  exact Finset.sum_congr rfl (fun σ _ => det_term p u v R σ)

end FQHEResearch.JainA05DoublePair
