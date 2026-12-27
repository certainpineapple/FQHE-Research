import FQHEResearch.ChargedPairCenterStep

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedProjection_two_center_terminal {a : ℕ} (κ : ℂ) (hκ : κ≠0)
    (S : Finset ℂ) (w : ℂ) (hw : w∉S)
    (T : (Fin 2→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hzero : chargedProjectionLinear κ T
      (chargedWCross (chargedCenterProduct S)*
        ((chargedVandermonde : MvPolynomial (Fin 2) ℂ)^2))=0) :
    chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T)=0 := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin 0) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ 0
  let H := chargedWCross (chargedCenterProduct S)*
    chargedPairSpectatorFactor 0
  have he : chargedWCross (chargedCenterProduct S)*
      ((chargedVandermonde : MvPolynomial (Fin 2) ℂ)^2) =
      (chargedDifference (0 : Fin 2) 1)^2*H := by
    rw [chargedVandermonde_sq_two_heads]
    dsimp [H]
    ring
  rw [he] at hzero
  have hsum := congrArg (chargedPairReduction 0 w) hzero
  rw [chargedProjectionLinear_eq_ordered_rows κ T ([0,1] : List (Fin 2))
    (chargedPairTailList_nodup 0) (chargedPairTailList_mem 0),map_zero] at hsum
  simp only [chargedRowsApply,map_sum,chargedPairReduction_C_mul] at hsum
  rw [chargedPairSuffix_sum 0] at hsum
  simp only [Fin.cons_zero,Fin.cons_succ] at hsum
  change (∑ u : Fin 0→Fin 2 × Fin a,∑ j : Fin 2 × Fin a,∑ i : Fin 2 × Fin a, (MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*chargedOrderedPairSymbolic κ w H i j))=0 at hsum
  simp_rw [chargedOrderedPairSymbolic_sum_reduction κ w H T (chargedTensorAlt_to_head T hAlt)] at hsum
  let u : Fin 0→Fin 2 × Fin a := Fin.elim0
  have hsingle : (Finset.univ : Finset (Fin 0→Fin 2 × Fin a))={u} := by
    ext v
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    funext i
    exact Fin.elim0 i
  rw [hsingle,Finset.sum_singleton] at hsum
  have hH : chargedPairSpecialize 0 w H =
      MvPolynomial.C (((chargedCenterProduct S).eval w)^8) := by
    dsimp [H]
    rw [map_mul,chargedPairSpecialize_spectator]
    have hv : (chargedVandermonde : MvPolynomial (Fin 0) ℂ)=1 := by simp [chargedVandermonde]
    simp only [hv,Finset.prod_empty,pow_two,one_mul,mul_one]
    unfold chargedWCross
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp [map_mul,map_pow,map_prod,chargedPairSpecialize_lift_zero,
      chargedPairSpecialize_lift_one,Fin.succ_zero_eq_one]
    ring
  have hw0 : (chargedCenterProduct S).eval w≠0 := by
    rw [chargedCenterProduct_eval]
    exact Finset.prod_ne_zero_iff.mpr (fun z hz=>sub_ne_zero.mpr (fun h=>hw (h.symm ▸ hz)))
  have hH0 : chargedPairSpecialize 0 w H≠0 := by
    rw [hH]
    exact MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hw0)
  have hc := MvPolynomial.C_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hH0)
  have hu : chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T) u=0 :=
    (mul_eq_zero.mp hc).resolve_left (mul_ne_zero (by norm_num) hκ)
  funext v
  have hv : v=u := by funext i; exact Fin.elim0 i
  simpa [hv] using hu

end FQHEResearch
