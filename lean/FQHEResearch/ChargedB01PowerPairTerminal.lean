import FQHEResearch.ChargedB01PowerCenters

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- The two-remaining-electron case has an actual scalar empty
tail. No fictitious N−2≥1 tensor is introduced. -/
theorem chargedPowerPair_two_center_terminal {a : ℕ} (p : ℕ) (hp : 1≤p)
    (κ : ℂ) (hκ : κ≠0) (S : Finset ℂ) (w : ℂ) (hw : w∉S)
    (T : (Fin 2→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (hzero : chargedPowerProjection κ (chargedPowerC p) T
      (chargedPowerWCross p (chargedCenterProduct S)*
        ((chargedVandermonde : MvPolynomial (Fin 2) ℂ)^p))=0) :
    chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T)=0 := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin 0) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ 0
  let H := chargedPowerWCross p (chargedCenterProduct S)*chargedPowerPairSpectator p 0
  have he : chargedPowerWCross p (chargedCenterProduct S)*
      ((chargedVandermonde : MvPolynomial (Fin 2) ℂ)^p)=
      (chargedDifference (0 : Fin 2) 1)^p*H := by
    rw [chargedVandermonde_power_two_heads]
    dsimp [H]
    ring
  rw [he] at hzero
  have hsum := congrArg (chargedPowerPairReduction p 0 w) hzero
  have hl : List.finRange 2=[(0:Fin 2),1] := by rfl
  unfold chargedPowerProjection chargedQPProjectOnList at hsum
  rw [hl,map_zero] at hsum
  simp only [map_sum,chargedPowerPairReduction_Cmul,chargedQPSecondRowsApply,
    chargedSecondRowAt_zero_C] at hsum
  rw [chargedPairSuffix_sum 0] at hsum
  simp only [Fin.cons_zero,Fin.cons_succ] at hsum
  change (∑ u : Fin 0→Fin 2 × Fin a,∑ j : Fin 2 × Fin a,∑ i : Fin 2 × Fin a,
      (MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*chargedPowerOrderedPair p κ w H i j))=0 at hsum
  simp_rw [chargedPowerOrderedPair_sum p hp κ w H T (chargedTensorAlt_to_head T hAlt)] at hsum
  let u : Fin 0→Fin 2 × Fin a := Fin.elim0
  have hsingle : (Finset.univ : Finset (Fin 0→Fin 2 × Fin a))={u} := by
    ext v
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    funext i
    exact Fin.elim0 i
  rw [hsingle,Finset.sum_singleton] at hsum
  have hH : chargedPairSpecialize 0 w H =
      MvPolynomial.C (((chargedCenterProduct S).eval w)^(4*p)) := by
    dsimp [H]
    rw [map_mul,chargedPowerPairSpecialize_spectator]
    have hv : (chargedVandermonde : MvPolynomial (Fin 0) ℂ)=1 := by simp [chargedVandermonde]
    have hE : (Finset.univ : Finset (Fin 0)) = ∅ := by
      ext i
      exact Fin.elim0 i
    simp only [hv,hE,Finset.prod_empty,one_pow,one_mul,mul_one]
    unfold chargedPowerWCross
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [map_mul,map_pow,map_prod,chargedPairSpecialize_lift_zero,
      chargedPairSpecialize_lift_one,Fin.succ_zero_eq_one,hE,Finset.prod_empty,mul_one]
    have hexp : 2*p+2*p = 4*p := by omega
    rw [←pow_add,hexp]
  have hw0 : (chargedCenterProduct S).eval w≠0 := by
    rw [chargedCenterProduct_eval]
    exact Finset.prod_ne_zero_iff.mpr (fun z hz=>sub_ne_zero.mpr (fun h=>hw (h.symm ▸ hz)))
  have hH0 : chargedPairSpecialize 0 w H≠0 := by
    rw [hH]
    exact MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ hw0)
  have hc := MvPolynomial.C_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hH0)
  have hu : chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T) u=0 :=
    (mul_eq_zero.mp hc).resolve_left (chargedPowerPairScalar_ne p hp κ hκ)
  funext v
  have hv : v=u := by funext i; exact Fin.elim0 i
  simpa [hv] using hu

end FQHEResearch
