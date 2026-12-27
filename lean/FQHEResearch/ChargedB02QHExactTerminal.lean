import FQHEResearch.ChargedTwoParticleTerminal

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Exact scalar terminal identity, retaining the actual constant from
the already checked two-particle physical reduction. -/
theorem chargedB02PairTerminal_exact {a : ℕ} (κ : ℂ)
    (S : Finset ℂ) (w : ℂ)
    (T : (Fin 2→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T) :
    chargedPairReduction 0 w
      (chargedProjectionLinear κ T
        (chargedWCross (chargedCenterProduct S)*
          ((chargedVandermonde : MvPolynomial (Fin 2) ℂ)^2))) =
      MvPolynomial.C (4*κ*((chargedCenterProduct S).eval w)^8*
        chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T) Fin.elim0) := by
  classical
  let H := chargedWCross (chargedCenterProduct S)*chargedPairSpectatorFactor 0
  have he : chargedWCross (chargedCenterProduct S)*
      ((chargedVandermonde : MvPolynomial (Fin 2) ℂ)^2) =
      (chargedDifference (0 : Fin 2) 1)^2*H := by
    rw [chargedVandermonde_sq_two_heads]
    dsimp [H]
    ring
  rw [he,chargedProjectionLinear_eq_ordered_rows κ T ([0,1] : List (Fin 2))
    (chargedPairTailList_nodup 0) (chargedPairTailList_mem 0)]
  simp only [chargedRowsApply,map_sum,chargedPairReduction_C_mul]
  rw [chargedPairSuffix_sum 0]
  simp only [Fin.cons_zero,Fin.cons_succ]
  change (∑ u : Fin 0→Fin 2 × Fin a,∑ j : Fin 2 × Fin a,∑ i : Fin 2 × Fin a,
    (MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*chargedOrderedPairSymbolic κ w H i j))=_
  simp_rw [chargedOrderedPairSymbolic_sum_reduction κ w H T (chargedTensorAlt_to_head T hAlt)]
  let u : Fin 0→Fin 2 × Fin a := Fin.elim0
  have hsingle : (Finset.univ : Finset (Fin 0→Fin 2 × Fin a))={u} := by
    ext v
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    funext i
    exact Fin.elim0 i
  rw [hsingle,Finset.sum_singleton]
  have hH : chargedPairSpecialize 0 w H = MvPolynomial.C (((chargedCenterProduct S).eval w)^8) := by
    dsimp [H]
    rw [map_mul,chargedPairSpecialize_spectator]
    have hv : (chargedVandermonde : MvPolynomial (Fin 0) ℂ)=1 := by simp [chargedVandermonde]
    simp only [hv,Finset.prod_empty,pow_two,one_mul,mul_one]
    unfold chargedWCross
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp [map_mul,map_pow,map_prod,chargedPairSpecialize_lift_zero,
      chargedPairSpecialize_lift_one,Fin.succ_zero_eq_one]
    ring
  rw [hH]
  simp only [map_mul,map_pow]
  dsimp [u]
  ring

end FQHEResearch
