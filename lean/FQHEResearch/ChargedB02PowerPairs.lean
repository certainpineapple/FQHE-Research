import FQHEResearch.ChargedB01PowerCenters
import FQHEResearch.ChargedB02QHProjectionAll

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Raw (p−1)-st derivative at the second coordinate of each pair,
with m singleton coordinates left untouched. This is (p−1)! times
the Taylor readout of B.5 for each pair. -/
noncomputable def chargedB02PowerPairs (p m : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→
      (MvPolynomial (Fin (chargedB02RemainingCount m h)) ℂ→ₗ[ℂ]MvPolynomial (Fin m) ℂ)
  | 0,_=>LinearMap.id
  | h+1,z=>(chargedB02PowerPairs p m h (Fin.tail z)).comp
    (chargedPowerPairReduction p (chargedB02RemainingCount m h) (z 0))

/-- Variant with the number of singletons recorded as n+1. -/
noncomputable def chargedB02PowerPairsPlus (p n : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→
      (MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ→ₗ[ℂ]MvPolynomial (Fin (n+1)) ℂ)
  | 0,_=>LinearMap.id
  | h+1,z=>(chargedB02PowerPairsPlus p n h (Fin.tail z)).comp
    (chargedPowerPairReduction p (chargedB02RemainingCount n h+1) (z 0))

noncomputable def chargedB02PowerFactor (p : ℕ) (κ : ℂ) :
    (h : ℕ)→Finset ℂ→(Fin h→ℂ)→ℂ
  | 0,_,_=>1
  | h+1,S,z=>chargedPowerPairScalar p κ*((chargedCenterProduct S).eval (z 0))^(4*p)*
    chargedB02PowerFactor p κ h (insert (z 0) S) (Fin.tail z)

theorem chargedB02PowerFactor_ne (p : ℕ) (hp : 1≤p) (κ : ℂ) (hκ : κ≠0) (h : ℕ)
    (S : Finset ℂ) (z : Fin h→ℂ) (hz : Function.Injective z)
    (hS : ∀ i,z i∉S) : chargedB02PowerFactor p κ h S z≠0 := by
  classical
  induction h generalizing S with
  | zero => simp [chargedB02PowerFactor]
  | succ h ih =>
    have hw : (chargedCenterProduct S).eval (z 0)≠0 := by
      rw [chargedCenterProduct_eval]
      exact Finset.prod_ne_zero_iff.mpr
        (fun v hv=>sub_ne_zero.mpr (fun he=>hS 0 (he.symm ▸ hv)))
    rw [chargedB02PowerFactor]
    refine mul_ne_zero (mul_ne_zero (chargedPowerPairScalar_ne p hp κ hκ) (pow_ne_zero _ hw))
      (ih (insert (z 0) S) (Fin.tail z) (fun i j h=>Fin.succ_inj.mp (hz h)) ?_)
    intro i hi
    rcases Finset.mem_insert.mp hi with h0|hs
    · exact Fin.succ_ne_zero i (hz h0)
    · exact hS i.succ hs

theorem chargedB02Power_empty (p q : ℕ) :
    (chargedPowerWCross p (chargedCenterProduct (∅ : Finset ℂ)) :
      MvPolynomial (Fin (q+1)) ℂ)=1 := by
  simp [chargedPowerWCross,chargedCenterProduct,chargedLiftRow]

theorem chargedB02PowerPairs_plus {a : ℕ} (p : ℕ) (hp : 1≤p) (κ : ℂ) (n h : ℕ)
    (S : Finset ℂ) (z : Fin h→ℂ) (hz : Function.Injective z)
    (hS : ∀ i,z i∉S)
    (T : (Fin (chargedB02RemainingCount n h+1)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T) :
    chargedB02PowerPairsPlus p n h z
      (chargedPowerProjection κ (chargedPowerC p) T (chargedPowerWCross p (chargedCenterProduct S)*
        ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ)^p))) =
      MvPolynomial.C (chargedB02PowerFactor p κ h S z)*
        chargedPowerProjection κ (chargedPowerC p) (chargedB02PairChain n h z T)
          (chargedPowerWCross p (chargedCenterProduct (S∪Finset.univ.image z))*
            ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^p)) := by
  classical
  induction h generalizing S with
  | zero =>
    simp [chargedB02PowerPairsPlus,chargedB02PowerFactor,chargedB02PairChain,chargedB02RemainingCount]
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
    simp only [chargedB02PowerPairsPlus,LinearMap.comp_apply,chargedB02PowerFactor,chargedB02PairChain]
    have he := chargedPowerPair_center_step (n:=chargedB02RemainingCount n h) p hp κ S w hw T hAlt
    refine (congrArg (chargedB02PowerPairsPlus p n h (Fin.tail z)) he).trans ?_
    rw [←MvPolynomial.smul_eq_C_mul,map_smul,MvPolynomial.smul_eq_C_mul]
    rw [ih (insert w S) (Fin.tail z) hzt hSt U hU,chargedB02PairCenterSet_union]
    dsimp only [w,U]
    rw [←mul_assoc,←map_mul]

end FQHEResearch
