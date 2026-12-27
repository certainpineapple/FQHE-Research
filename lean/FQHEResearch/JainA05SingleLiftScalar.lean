import FQHEResearch.JainA05SingleLiftMarker

/-! The marker of the contracted determinant reads off the product
of the three Euler eigenvalues for the identity assignment. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05SingleLift
open JainA02RelativeIdeal JainA05LocalRows JainA05PairSweep JainA05RowSweep
open JainA05PairJet JainA05PairSum JainA05RowPermutation

variable {p : ℕ}

noncomputable def scale (p : ℕ) : ℂ := p * beta p * (5*p+3) * (2*p+1)

theorem scale_ne (hp : 1 ≤ p) : scale p ≠ 0 := by
  have h₁ : beta p = (3*(p:ℂ)+1)/2 := by unfold beta c; ring
  unfold scale
  rw [h₁]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (div_ne_zero ?_ (by norm_num))) ?_) ?_
  · exact_mod_cast (by omega : p ≠ 0)
  · exact_mod_cast (by omega : 3*p+1 ≠ 0)
  · exact_mod_cast (by omega : 5*p+3 ≠ 0)
  · exact_mod_cast (by omega : 2*p+1 ≠ 0)

theorem weight_head (p : ℕ) (σ : Perm (Fin 5)) (h₀ : σ 0 = 0) (h₁ : σ 1 ≠ 1) :
    weight p 0 (rows p 1) σ = 0 := by
  have hn : σ 1 ≠ 0 := by rw [← h₀]; exact σ.injective.ne (by decide)
  rw [weight,rows_nonzero p _ hn,right_D,Polynomial.eval_pow,Polynomial.eval_X,
    zero_pow (by omega : (σ 1).val-1 ≠ 0),mul_zero]

theorem id_marker (p : ℕ) :
    coeff (profile p (p+1))
        (sweepRows (input p 0) (tail (rows p 1 ∘ (1:Perm (Fin 5))))) =
      ∏ i : Fin 3, mult p i.val (profile p p i) := by
  have hs : shifts 1 = (Fin.val : Fin 3 → ℕ) := by funext i; rfl
  have he : profile p (p+1) = increment Fin.val Finset.univ + profile p p := by
    ext i
    rw [Finsupp.add_apply,increment_apply,if_pos (Finset.mem_univ _),profile_val,profile_val]
    ring
  rw [he,shifts_tail p rfl rfl,hs,tail_coeff,input_zero,(baseline_initial _ _).2,mul_one]

theorem marker_read (hp : 1 ≤ p) :
    coeff (profile p (p+1)) (chargedPowerPairReduction p 3 0 (lift p 1)) =
      ((p-1).factorial:ℂ) * scale p := by
  have hH : chargedPairSpecialize 3 0 (chargedPowerPairSpectator p 3) = input p 0 := by
    rw [chargedPowerPairSpecialize_spectator,input,charged_eq_Delta]
  rw [lift,first_pair hp,hH,coeff_smul,coeff_sum,Finset.sum_eq_single (1 : Perm (Fin 5))]
  · have hw : weight p 0 (rows p 1) 1 = 1 := by
      rw [weight,Perm.one_apply,Perm.one_apply,rows_nonzero p _ (by decide : (1:Fin 5) ≠ 0)]
      simp [signC,rows]
    rw [hw,one_smul,id_marker,smul_eq_mul]
    simp only [Fin.prod_univ_succ,mult,profile_val,scale,beta,c,chargedPowerPairScalar]
    norm_num
    ring
  · intro σ _ hσ
    by_cases h₀ : σ 0 = 0
    · by_cases h₁ : σ 1 = 1
      · rw [coeff_smul]
        rw [smul_eq_mul]
        apply mul_eq_zero_of_right
        by_contra hn
        exact hσ (marker_forces_id hp h₀ h₁ hn)
      · rw [weight_head p σ h₀ h₁,zero_smul,coeff_zero]
    · rw [weight_zero p _ _ _ h₀,zero_smul,coeff_zero]
  · simp

end FQHEResearch.JainA05SingleLift