import FQHEResearch.ChargedBackwardQuotient

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedNext_center_common_kernel {a n : ℕ} (S : Finset ℂ) (w : ℂ)
    (T : (Fin (n+3)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hKer : ∀ z∈S,∀ b : Fin 2,chargedContract (chargedEvalCovector b z) T=0) :
    let U := chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T)
    chargedTensorAlt U ∧
      ∀ z∈insert w S,∀ b : Fin 2,chargedContract (chargedEvalCovector b z) U=0 := by
  classical
  let old : Finset ((Fin 2 × Fin a)→ℂ) :=
    S.biUnion (fun z=>(Finset.univ : Finset (Fin 2)).image (fun b=>chargedEvalCovector b z))
  have hOld : ∀ v∈old,chargedContract v T=0 := by
    intro v hv
    obtain ⟨z,hz,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact hKer z hz b
  obtain ⟨hA,hF,hG,hO⟩ := chargedPairContract_all_kernel T hAlt
    (chargedEvalCovector 0 w) (chargedEvalCovector 1 w) old hOld
  refine ⟨hA,?_⟩
  intro z hz b
  rcases Finset.mem_insert.mp hz with rfl|hs
  · have hb : b=0 ∨ b=1 := by omega
    rcases hb with rfl|rfl
    · exact hF
    · exact hG
  · apply hO
    exact Finset.mem_biUnion.mpr ⟨z,hs,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩

/-- Strong induction on the number of remaining unpaired electrons.
The physical W cross is retained and all old/new kernels are exact. -/
theorem chargedPhysical_remaining_injective (a : ℕ) (κ : ℂ) (hκ : κ≠0)
    (n : ℕ) (S : Finset ℂ) (ha : a+2≤n+1+2*S.card)
    (T : (Fin (n+1)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hKer : ∀ w∈S,∀ b : Fin 2,chargedContract (chargedEvalCovector b w) T=0)
    (hzero : chargedProjectionLinear κ T (chargedWCross (chargedCenterProduct S)*
      ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^2))=0) : T=0 := by
  classical
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    cases n with
    | zero => exact chargedBackward_quotient_single κ hκ S ha T hAlt hKer hzero
    | succ n =>
      apply chargedBackward_quotient_many κ hκ S (by omega) T hAlt hKer hzero
      intro w hw
      cases n with
      | zero =>
        exact chargedProjection_two_center_terminal κ hκ S w hw T hAlt hzero
      | succ k =>
        let U := chargedContract (chargedEvalCovector 1 w)
          (chargedContract (chargedEvalCovector 0 w) T)
        obtain ⟨hUalt,hUker⟩ := chargedNext_center_common_kernel S w T hAlt hKer
        have hUzero : chargedProjectionLinear κ U (chargedWCross (chargedCenterProduct (insert w S))*
            ((chargedVandermonde : MvPolynomial (Fin (k+1)) ℂ)^2))=0 := by
          letI : NoZeroDivisors (MvPolynomial (Fin (k+1)) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ (k+1)
          have he := congrArg (chargedPairReduction (k+1) w) hzero
          rw [chargedProjection_pair_center_step κ S w hw T hAlt,map_zero] at he
          have hw0 : (chargedCenterProduct S).eval w≠0 := by
            rw [chargedCenterProduct_eval]
            exact Finset.prod_ne_zero_iff.mpr (fun z hz=>sub_ne_zero.mpr (fun h=>hw (h.symm ▸ hz)))
          have hn : MvPolynomial.C (4*κ*((chargedCenterProduct S).eval w)^8)≠
              (0 : MvPolynomial (Fin (k+1)) ℂ) :=
            MvPolynomial.C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hκ) (pow_ne_zero _ hw0))
          exact (mul_eq_zero.mp he).resolve_left hn
        have ha' : a+2≤k+1+2*(insert w S).card := by
          rw [Finset.card_insert_of_not_mem hw]
          omega
        exact ih k (by omega) (insert w S) ha' U hUalt hUker hUzero

theorem chargedWCross_empty (n : ℕ) :
    (chargedWCross (chargedCenterProduct (∅ : Finset ℂ)) :
      MvPolynomial (Fin (n+1)) ℂ)=1 := by
  simp [chargedCenterProduct,chargedWCross,chargedLiftRow]

/-- B01 Eq12 exact original physical coefficient map, on alternating
coordinate tensors in the reversible (f,g) row coordinates of Eq13. -/
theorem chargedB01_physical_injective (a s : ℕ) (ha : a+2≤s)
    (κ : ℂ) (hκ : κ≠0)
    (T : (Fin s→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hzero : chargedProjectionLinear κ T
      ((chargedVandermonde : MvPolynomial (Fin s) ℂ)^2)=0) : T=0 := by
  classical
  cases s with
  | zero => omega
  | succ n =>
    apply chargedPhysical_remaining_injective a κ hκ n ∅ (by simpa using ha) T hAlt
    · intro w hw
      exact False.elim (Finset.not_mem_empty _ hw)
    · simpa [chargedWCross_empty] using hzero

end FQHEResearch
