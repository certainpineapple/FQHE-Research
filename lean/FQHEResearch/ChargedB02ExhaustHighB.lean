import FQHEResearch.ChargedB02PairCovectors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace FQHEResearch
open scoped BigOperators

/-- A matrix with b+1 distinct columns supported on only b rows has
zero determinant; exact Leibniz proof, no rank assumptions. -/
theorem chargedB02_det_too_many_marked {s b : ℕ}
    (M : Matrix (Fin s) (Fin s) ℂ) (S : Finset (Fin s)) (hS : S.card=b)
    (j : Fin (b+1)→Fin s) (hj : Function.Injective j)
    (hzero : ∀ r∉S,∀ k,M r (j k)=0) : M.det=0 := by
  classical
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  have hn : ¬∀ k,σ (j k)∈S := by
    intro h
    let f : Fin (b+1)→↥S := fun k=>⟨σ (j k),h k⟩
    have hf : Function.Injective f := by
      intro i k he
      apply hj
      apply σ.injective
      exact congrArg Subtype.val he
    have hc := Fintype.card_le_of_injective f hf
    simp [hS] at hc
  push_neg at hn
  obtain ⟨k,hk⟩ := hn
  have hprod : (∏ i : Fin s, M (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ (j k)) (show (fun i : Fin s => M (σ i) i) (j k) = 0 from hzero _ hk k)
  rw [hprod,smul_zero]

/-- Actual pair contractions of a filled lowest shell and b selected
high rows exhaust every B covector. The hypothesis hLow is precisely
the lowest-shell row's B=0 statement, independently proved below. -/
theorem chargedB02PairChain_BKernel {a n h : ℕ} (z : Fin h→ℂ)
    (A : Matrix (Fin (chargedB02RemainingCount n h+1)) (Fin 2 × Fin a) ℂ)
    (S : Finset (Fin (chargedB02RemainingCount n h+1))) (hS : S.card=h)
    (hLow : ∀ r∉S,∀ w,
      (∑ t : Fin 2 × Fin a,A r t*chargedB02BasisB w t)=0) :
    chargedB02BKernel (n+1) (chargedB02PairChain n h z (chargedWedgeTensor A)) := by
  classical
  intro w
  funext u
  let F : Fin (n+1)→(Fin 2 × Fin a)→ℂ :=
    Fin.cons (chargedB02BasisB w) (fun i r=>if r=u i then 1 else 0)
  have he : chargedB02CovectorEval F (chargedB02PairChain n h z (chargedWedgeTensor A)) =
      chargedContract (chargedB02BasisB w) (chargedB02PairChain n h z (chargedWedgeTensor A)) u := by
    rw [chargedB02CovectorEval_head]
    simp only [F,Fin.cons_zero,Fin.cons_succ]
    exact chargedB02CovectorEval_delta _ u
  change chargedContract (chargedB02BasisB w) (chargedB02PairChain n h z (chargedWedgeTensor A)) u=0
  rw [←he,chargedB02PairChain_covector_eval _ _ _ _ _ (chargedWedgeTensor_alt A),chargedB02CovectorEval_wedge]
  apply chargedB02_det_too_many_marked _ S hS (chargedB02MarkedB n h)
    (chargedB02MarkedB_injective n h)
  intro r hr k
  obtain ⟨v,hv⟩ := chargedB02MarkedB_covector n h z F w rfl k
  change (∑ t : Fin 2 × Fin a,A r t*chargedB02Interleave n h z F (chargedB02MarkedB n h k) t)=0
  rw [hv]
  exact hLow r hr v

end FQHEResearch
