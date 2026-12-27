import FQHEResearch.ChargedB02QHExactTerminal
import FQHEResearch.ChargedB02QHExactPairReadout

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedB02AllPairChain {a : ℕ} :
    (h : ℕ)→(Fin h→ℂ)→((Fin (chargedB02RemainingCount 0 h)→Fin 2 × Fin a)→ℂ)→ℂ
  | 0,_,T=>T Fin.elim0
  | h+1,z,T=>chargedB02AllPairChain h (Fin.tail z)
    (chargedContract (chargedEvalCovector 1 (z 0)) (chargedContract (chargedEvalCovector 0 (z 0)) T))

noncomputable def chargedB02AllPairReadout :
    (h : ℕ)→(Fin h→ℂ)→MvPolynomial (Fin (chargedB02RemainingCount 0 h)) ℂ→MvPolynomial (Fin 0) ℂ
  | 0,_,P=>P
  | h+1,z,P=>chargedB02AllPairReadout h (Fin.tail z)
    (chargedPairReduction (chargedB02RemainingCount 0 h) (z 0) P)

theorem chargedB02AllPairReadout_C_mul (h : ℕ) (z : Fin h→ℂ)
    (c : ℂ) (P : MvPolynomial (Fin (chargedB02RemainingCount 0 h)) ℂ) :
    chargedB02AllPairReadout h z (MvPolynomial.C c*P)=MvPolynomial.C c*chargedB02AllPairReadout h z P := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [chargedB02AllPairReadout]
    have he := chargedPairReduction_C_mul (chargedB02RemainingCount 0 h) (z 0) c P
    exact (congrArg (chargedB02AllPairReadout h (Fin.tail z)) he).trans (ih (Fin.tail z) (chargedPairReduction (chargedB02RemainingCount 0 h) (z 0) P))

/-- Exact all-pair physical branch (d=1 in original +d theorem). -/
theorem chargedB02AllPairReadout_physical {a : ℕ} (κ : ℂ) (h : ℕ)
    (S : Finset ℂ) (z : Fin (h+1)→ℂ) (hz : Function.Injective z)
    (hS : ∀ i,z i∉S)
    (T : (Fin (chargedB02RemainingCount 0 h+2)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T) :
    chargedB02AllPairReadout (h+1) z
      (chargedProjectionLinear κ T
        (chargedWCross (chargedCenterProduct S)*
          ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount 0 h+2)) ℂ)^2))) =
      MvPolynomial.C (chargedB02PairScalar κ (h+1) S z*chargedB02AllPairChain (h+1) z T) := by
  classical
  induction h generalizing S with
  | zero =>
    simp only [chargedB02AllPairReadout,chargedB02RemainingCount,chargedB02PairScalar,
      chargedB02AllPairChain,mul_one]
    exact chargedB02PairTerminal_exact κ S (z 0) T hAlt
  | succ h ih =>
    let w := z 0
    let U := chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T)
    have hw : w∉S := hS 0
    have hU : chargedTensorAlt U := chargedTensorAlt_contract _ (chargedTensorAlt_contract T hAlt _) _
    have hzt : Function.Injective (Fin.tail z) := by
      intro i j he
      exact Fin.succ_inj.mp (hz he)
    have hSt : ∀ i,Fin.tail z i∉insert w S := by
      intro i hm
      rcases Finset.mem_insert.mp hm with hm|hm
      · exact Fin.succ_ne_zero i (hz hm)
      · exact hS i.succ hm
    change chargedB02AllPairReadout (h+1) (Fin.tail z) (chargedPairReduction (chargedB02RemainingCount 0 (h+1)) w (chargedProjectionLinear κ T (chargedWCross (chargedCenterProduct S)*chargedVandermonde^2))) = MvPolynomial.C ((4*κ*(chargedCenterProduct S).eval w^8)*chargedB02PairScalar κ (h+1) (insert w S) (Fin.tail z)*chargedB02AllPairChain (h+1) (Fin.tail z) U)
    have he := chargedProjection_pair_center_step (n:=chargedB02RemainingCount 0 h+1) κ S w hw T hAlt
    refine (congrArg (chargedB02AllPairReadout (h+1) (Fin.tail z)) he).trans ?_
    let P : MvPolynomial (Fin (chargedB02RemainingCount 0 (h+1))) ℂ := chargedProjectionLinear κ U (chargedWCross (chargedCenterProduct (insert w S))*chargedVandermonde^2)
    have hc := chargedB02AllPairReadout_C_mul (h+1) (Fin.tail z) (4*κ*(chargedCenterProduct S).eval w^8) P
    refine hc.trans ?_
    have hi := ih (insert w S) (Fin.tail z) hzt hSt U hU
    refine (congrArg (fun p : MvPolynomial (Fin 0) ℂ=>MvPolynomial.C (4*κ*(chargedCenterProduct S).eval w^8)*p) hi).trans ?_
    rw [←map_mul]
    congr 1 <;> ring

end FQHEResearch
