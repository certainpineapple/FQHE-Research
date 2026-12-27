import FQHEResearch.ChargedPairCenterStep
import FQHEResearch.ChargedTwoParticleTerminal

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Recursion chosen so the two removed leading slots are definitionally
the same Fin.cons convention as the actual PairCenterStep. -/
def chargedB02RemainingCount (n : ℕ) : ℕ→ℕ
  | 0=>n
  | h+1=>chargedB02RemainingCount n h+2

theorem chargedB02RemainingCount_eq (n h : ℕ) :
    chargedB02RemainingCount n h=n+2*h := by
  induction h with
  | zero => simp [chargedB02RemainingCount]
  | succ h ih => simp only [chargedB02RemainingCount,ih,Nat.mul_succ,Nat.add_assoc]

noncomputable def chargedB02PairChain {a : ℕ} (n : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→
      ((Fin (chargedB02RemainingCount n h+1)→Fin 2 × Fin a)→ℂ)→
      ((Fin (n+1)→Fin 2 × Fin a)→ℂ)
  | 0,_,T=>T
  | h+1,z,T=>chargedB02PairChain n h (Fin.tail z)
    (chargedContract (chargedEvalCovector 1 (z 0)) (chargedContract (chargedEvalCovector 0 (z 0)) T))

/-- Actual repeated physical pair reductions with nonempty surviving
configuration, retaining every old center in the W cross. -/
theorem chargedB02PairChain_zero {a : ℕ} (κ : ℂ) (hκ : κ≠0) (n h : ℕ)
    (S : Finset ℂ) (z : Fin h→ℂ) (hz : Function.Injective z)
    (hS : ∀ i,z i∉S)
    (T : (Fin (chargedB02RemainingCount n h+1)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T)
    (hzero : chargedProjectionLinear κ T
      (chargedWCross (chargedCenterProduct S)*
        ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ)^2))=0) :
    chargedProjectionLinear κ (chargedB02PairChain n h z T)
      (chargedWCross (chargedCenterProduct (S∪(Finset.univ.image z)))*
        ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^2))=0 := by
  classical
  induction h generalizing S with
  | zero => simpa [chargedB02PairChain,chargedB02RemainingCount] using hzero
  | succ h ih =>
    let w := z 0
    let U := chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T)
    have hw : w∉S := hS 0
    have hU : chargedTensorAlt U :=
      chargedTensorAlt_contract _ (chargedTensorAlt_contract T hAlt _) _
    have hp : chargedProjectionLinear κ U
        (chargedWCross (chargedCenterProduct (insert w S))*
          ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ)^2))=0 := by
      letI : NoZeroDivisors (MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ) :=
        finiteMvPolynomial_noZeroDivisors ℂ _
      have hzero' := congrArg (chargedPairReduction (chargedB02RemainingCount n h+1) w) hzero
      have hstep := chargedProjection_pair_center_step (n:=chargedB02RemainingCount n h) κ S w hw T hAlt
      have he := hstep.symm.trans hzero'
      rw [map_zero] at he
      have hw0 : (chargedCenterProduct S).eval w≠0 := by
        rw [chargedCenterProduct_eval]
        exact Finset.prod_ne_zero_iff.mpr (fun v hv=>sub_ne_zero.mpr (fun hh=>hw (hh.symm ▸ hv)))
      exact (mul_eq_zero.mp he).resolve_left
        (MvPolynomial.C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hκ) (pow_ne_zero _ hw0)))
    have hzt : Function.Injective (Fin.tail z) := by
      intro i j h
      exact Fin.succ_inj.mp (hz h)
    have hSt : ∀ i,Fin.tail z i∉insert w S := by
      intro i hm
      rcases Finset.mem_insert.mp hm with hm|hm
      · exact Fin.succ_ne_zero i (hz hm)
      · exact hS i.succ hm
    have hset : insert w S ∪ Finset.univ.image (Fin.tail z)=S∪Finset.univ.image z := by
      ext v
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ((rfl|hv)|⟨j,rfl⟩)
        · exact Or.inr ⟨0,rfl⟩
        · exact Or.inl hv
        · exact Or.inr ⟨j.succ,rfl⟩
      · rintro (hv|⟨j,rfl⟩)
        · exact Or.inl (Or.inr hv)
        · refine Fin.cases ?_ ?_ j
          · exact Or.inl (Or.inl rfl)
          · intro k
            exact Or.inr ⟨k,rfl⟩
    have hh := ih (insert w S) (Fin.tail z) hzt hSt U hU hp
    rw [hset] at hh
    exact hh

end FQHEResearch
