import FQHEResearch.ChargedB02PowerPairs

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- The terminal contraction at q=0. Its normalization matters when
recovering amplitudes and cannot be discarded as in a kernel test. -/
theorem chargedB02PowerTerminal {a : ℕ} (p : ℕ) (hp : 1≤p)
    (κ : ℂ) (S : Finset ℂ) (w : ℂ)
    (T : (Fin 2→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T) :
    chargedPowerPairReduction p 0 w
      (chargedPowerProjection κ (chargedPowerC p) T
        (chargedPowerWCross p (chargedCenterProduct S)*
          ((chargedVandermonde : MvPolynomial (Fin 2) ℂ)^p)))=
    MvPolynomial.C (chargedPowerPairScalar p κ*((chargedCenterProduct S).eval w)^(4*p)*
      chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T)
        Fin.elim0) := by
  classical
  let H := chargedPowerWCross p (chargedCenterProduct S)*chargedPowerPairSpectator p 0
  have he : chargedPowerWCross p (chargedCenterProduct S)*
      ((chargedVandermonde : MvPolynomial (Fin 2) ℂ)^p)=
      (chargedDifference (0 : Fin 2) 1)^p*H := by
    rw [chargedVandermonde_power_two_heads]
    dsimp [H]
    ring
  rw [he]
  have hl : List.finRange 2=[(0:Fin 2),1] := by rfl
  unfold chargedPowerProjection chargedQPProjectOnList
  rw [hl]
  simp only [map_sum,chargedPowerPairReduction_Cmul,chargedQPSecondRowsApply,
    chargedSecondRowAt_zero_C]
  rw [chargedPairSuffix_sum 0]
  simp only [Fin.cons_zero,Fin.cons_succ]
  change (∑ u : Fin 0→Fin 2 × Fin a,∑ j : Fin 2 × Fin a,∑ i : Fin 2 × Fin a,
      (MvPolynomial.C (T (Fin.cons i (Fin.cons j u)))*chargedPowerOrderedPair p κ w H i j))=_
  simp_rw [chargedPowerOrderedPair_sum p hp κ w H T (chargedTensorAlt_to_head T hAlt)]
  let u : Fin 0→Fin 2 × Fin a := Fin.elim0
  have hsingle : (Finset.univ : Finset (Fin 0→Fin 2 × Fin a))={u} := by
    ext v
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    funext i
    exact Fin.elim0 i
  rw [hsingle,Finset.sum_singleton]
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
  rw [hH]
  simp only [map_mul,map_pow]
  dsimp only [u]
  ring

/-- The d=1 case of B.8 has no unpaired residual electrons. -/
theorem chargedB02PowerPairs_all {a : ℕ} (p : ℕ) (hp : 1≤p) (κ : ℂ) (h : ℕ)
    (S : Finset ℂ) (z : Fin (h+1)→ℂ) (hz : Function.Injective z)
    (hS : ∀ i,z i∉S)
    (T : (Fin (chargedB02RemainingCount 0 h+2)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T) :
    chargedB02PowerPairs p 0 (h+1) z
      (chargedPowerProjection κ (chargedPowerC p) T
        (chargedPowerWCross p (chargedCenterProduct S)*
          ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount 0 h+2)) ℂ)^p))) =
      MvPolynomial.C (chargedB02PowerFactor p κ (h+1) S z*chargedB02AllPairChain (h+1) z T) := by
  classical
  induction h generalizing S with
  | zero =>
    simp only [chargedB02PowerPairs,chargedB02RemainingCount,chargedB02PowerFactor,
      chargedB02AllPairChain,mul_one,LinearMap.comp_apply,LinearMap.id_apply]
    exact chargedB02PowerTerminal p hp κ S (z 0) T hAlt
  | succ h ih =>
    let w := z 0
    let U := chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T)
    have hw : w∉S := hS 0
    have hU : chargedTensorAlt U := chargedTensorAlt_contract _ (chargedTensorAlt_contract T hAlt _) _
    have hzt : Function.Injective (Fin.tail z) := fun i j he=>Fin.succ_inj.mp (hz he)
    have hSt : ∀ i,Fin.tail z i∉insert w S := by
      intro i hm
      rcases Finset.mem_insert.mp hm with hm|hm
      · exact Fin.succ_ne_zero i (hz hm)
      · exact hS i.succ hm
    rw [chargedB02PowerPairs,LinearMap.comp_apply,chargedB02PowerFactor,chargedB02AllPairChain]
    have he := chargedPowerPair_center_step (n:=chargedB02RemainingCount 0 h+1) p hp κ S w hw T hAlt
    refine (congrArg (chargedB02PowerPairs p 0 (h+1) (Fin.tail z)) he).trans ?_
    rw [←MvPolynomial.smul_eq_C_mul,map_smul,MvPolynomial.smul_eq_C_mul]
    have hi := ih (insert w S) (Fin.tail z) hzt hSt U hU
    refine (congrArg (fun Q : MvPolynomial (Fin 0) ℂ=>
      MvPolynomial.C (chargedPowerPairScalar p κ*(chargedCenterProduct S).eval w^(4*p))*Q)
      hi).trans ?_
    rw [←map_mul]
    dsimp only [w,U]
    rw [←mul_assoc]

end FQHEResearch
