import FQHEResearch.ChargedComponentQuotientResidueZero
import FQHEResearch.ChargedProjectionWFactor
import FQHEResearch.ChargedWeightedPoles

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedCenterProduct_derivative_sum (S : Finset ℂ) :
    (chargedCenterProduct S).derivative =
      ∑ w∈S,chargedCenterProduct (S.erase w) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [chargedCenterProduct]
  | @insert w S hw ih =>
    rw [chargedCenterProduct_insert S w hw,derivative_mul,derivative_sub,derivative_X,
      derivative_C,sub_zero,one_mul,ih,Finset.sum_insert hw,Finset.erase_insert hw,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    have hne : z≠w := fun h=>hw (h ▸ hz)
    have he : (insert w S).erase z=insert w (S.erase z) := by
      ext t
      simp only [Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨ht, rfl|hm⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨ht,hm⟩
      · rintro (rfl|⟨ht,hm⟩)
        · exact ⟨Ne.symm hne,Or.inl rfl⟩
        · exact ⟨ht,Or.inr hm⟩
    rw [he,chargedCenterProduct_insert _ _ (fun h=>hw (Finset.mem_erase.mp h).2)]

/-- Eq14's actual 7/2 coefficient is the constant positive pole weight. -/
theorem chargedPoleNumerator_constant (S : Finset ℂ) :
    chargedPoleNumerator S (fun _=>(7/2:ℝ)) =
      C (7/2:ℂ)*(chargedCenterProduct S).derivative := by
  classical
  rw [chargedCenterProduct_derivative_sum,Finset.mul_sum]
  unfold chargedPoleNumerator
  apply Finset.sum_congr rfl
  intro w hw
  norm_num

theorem chargedLiftRow_eval_const {n : ℕ} (i : Fin (n+1)) (w : ℂ) (p : ℂ[X]) :
    MvPolynomial.eval (fun _ : Fin (n+1)=>w) (chargedLiftRow i p)=p.eval w := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp only [chargedLiftRow_add,map_add,eval_add,hp,hr]
  | monomial k c => simp [chargedLiftRow,Polynomial.eval₂_monomial,Polynomial.eval_monomial]

theorem chargedWCross_center_nonzero (n : ℕ) (S : Finset ℂ) :
    (chargedWCross (chargedCenterProduct S) : MvPolynomial (Fin (n+1)) ℂ)≠0 := by
  classical
  letI : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k : ℂ)) (by
    intro a b h; change (a:ℂ)=(b:ℂ) at h; exact_mod_cast h)
  obtain ⟨w,hw⟩ := S.finite_toSet.exists_not_mem
  intro h
  have hz := congrArg (MvPolynomial.eval (fun _ : Fin (n+1)=>w)) h
  simp only [chargedWCross,map_prod,map_pow,chargedLiftRow_eval_const,map_zero] at hz
  have hn : (chargedCenterProduct S).eval w≠0 := by
    rw [chargedCenterProduct_eval]
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    exact sub_ne_zero.mpr (fun h=>hw (h.symm ▸ hz))
  exact (Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ hn)) hz

/-- Final nonempty quotient step: exact original W cross and 7/2 weights.
No additional analytic or polynomial assumptions. -/
theorem chargedProjection_W_quotient_zero {a n : ℕ} (κ : ℂ) (hκ : κ≠0)
    (S : Finset ℂ) (Q : (Fin (n+1)→Fin 2 × Fin (a-S.card))→ℂ)
    (R : (Fin (n+1)→Fin 2)→MvPolynomial (Fin (n+1)) ℂ)
    (ha : S.card≤a)
    (hQ : ∀ ε,chargedComponentMvPolynomial Q ε=chargedVandermonde*R ε)
    (hc : a-S.card<n+1 ∨ a-S.card-(n+1)+2≤S.card)
    (hzero : chargedProjectionLinear κ
      (chargedTensorTransform
        (chargedBlockMatrix (chargedMultiplyMatrix (chargedCenterProduct S) :
          Fin a→Fin (a-S.card)→ℂ)) (n+1) Q)
      (chargedWCross (chargedCenterProduct S)*(chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^2)=0) :
    Q=0 := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin (n+1)) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ (n+1)
  have hd : (chargedCenterProduct S).natDegree+(a-S.card)≤a := by
    rw [chargedCenterProduct_natDegree]
    omega
  rw [chargedProjection_W_factor κ _ hd Q _,←chargedPoleNumerator_constant] at hzero
  exact chargedComponent_quotient_residue_zero κ hκ S (fun _=>(7/2:ℝ))
    (by intro w hw; norm_num) Q R hQ hc
    ((mul_eq_zero.mp hzero).resolve_left (chargedWCross_center_nonzero n S))

end FQHEResearch
