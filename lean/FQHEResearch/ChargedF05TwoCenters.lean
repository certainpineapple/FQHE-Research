import FQHEResearch.JainA05PairSum

/-! W.C–E. Double pair readout for any number of remaining singletons.
The two centers are fixed at zero and one. -/

open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows JainA05RowSweep
open JainA05PairJet JainA05PairSweep JainA05PairSum

variable {n p : ℕ}

def readPairs (p : ℕ) : P (n+4) →ₗ[ℂ] P n :=
  (chargedPowerPairReduction p (n+1) 1).comp (chargedPowerPairReduction p (n+3) 0)

def input (p : ℕ) : P n :=
  (∏ i : Fin (n+1), (X i*(X i-1))^(2*p)) * chargedVandermonde^p

def cross (p : ℕ) : P (n+2) := ∏ i : Fin (n+3), X i ^ (2*p)

theorem first_input :
    chargedPairSpecialize (n+3) 0 (chargedPowerPairSpectator p (n+3)) =
      chargedDifference 0 1 ^ p * (chargedPowerPairSpectator p (n+1) * cross p) := by
  rw [chargedPowerPairSpecialize_spectator,chargedVandermonde_power_two_heads p (n+1)]
  simp only [map_zero,sub_zero,cross]
  ring

theorem last_input :
    chargedPairSpecialize (n+1) 1 (chargedPowerPairSpectator p (n+1) * cross p) =
      input p := by
  rw [map_mul,chargedPowerPairSpecialize_spectator]
  have hx : chargedPairSpecialize (n+1) 1 (cross p) =
      ∏ i : Fin (n+1), X i ^ (2*p) := by
    rw [cross,Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [map_mul,map_pow,map_prod,Fin.succ_zero_eq_one,chargedPairSpecialize_X_zero,
      chargedPairSpecialize_X_one,chargedPairSpecialize_X_tail,map_one,one_pow,one_mul]
  rw [hx,input]
  simp only [map_one,mul_pow,Finset.prod_mul_distrib]
  ring

def shift (i : Fin (n+3)) := i.succ.succ

theorem shift_inj : Function.Injective (shift (n:=n)) :=
  fun _ _ h => Fin.succ_inj.mp (Fin.succ_inj.mp h)

theorem shift_swap (i : Fin (n+3)) :
    swap (shift (n:=n) 0) (shift 1) (shift i) = shift (swap 0 1 i) := by
  by_cases h : i = 0
  · subst i; rw [swap_apply_left,swap_apply_left]
  by_cases g : i = 1
  · subst i; rw [swap_apply_right,swap_apply_right]
  rw [swap_apply_of_ne_of_ne ((shift_inj (n:=n)).ne h) ((shift_inj (n:=n)).ne g),
    swap_apply_of_ne_of_ne h g]

theorem readPairs_det (hp : 1 ≤ p) (r : Fin (n+5) → Row) :
    readPairs p (localDet p r) =
      (chargedPowerPairScalar p 1)^2 •
        ∑ σ : Perm (Fin (n+5)), (JainA05PairSum.weight p 0 r σ *
          left p 1 (tail (r ∘ σ) 0) * right 1 (tail (r ∘ σ) 1)) •
          sweepRows (input p) (tail (tail (r ∘ σ))) := by
  let a := shift (n:=n) 0
  let b := shift (n:=n) 1
  have ha (σ : Perm (Fin (n+5))) :
      JainA05PairSum.weight p 0 r (σ * swap a b) = -JainA05PairSum.weight p 0 r σ := by
    rw [JainA05PairSum.weight,JainA05PairSum.weight,signC_swap _ ((shift_inj (n:=n)).ne (by simp))]
    have hn (i : Fin (n+3)) : (1 : Fin (n+5)) ≠ shift i := by
      intro h
      exact Fin.succ_ne_zero i (Fin.succ_inj.mp h.symm)
    simp only [Perm.mul_apply,swap_apply_of_ne_of_ne (show 0 ≠ a from (Fin.succ_ne_zero _).symm)
      (show 0 ≠ b from (Fin.succ_ne_zero _).symm),swap_apply_of_ne_of_ne (show 1 ≠ a from hn 0) (show 1 ≠ b from hn 1),neg_mul]
  have hr (σ : Perm (Fin (n+5))) :
      tail (r ∘ (σ * swap a b : Perm (Fin (n+5)))) = tail (r ∘ σ) ∘ swap 0 1 := by
    funext i
    exact congrArg (r ∘ σ) (shift_swap i)
  rw [readPairs,LinearMap.comp_apply,first_pair hp,map_smul,first_input]
  rw [contract hp 1 _ (Equiv.mulRight (swap a b)) (JainA05PairSum.weight p 0 r)
    (fun σ => tail (r ∘ σ)) ha hr,smul_smul,← pow_two,last_input]

end FQHEResearch.OrbitalWindow
