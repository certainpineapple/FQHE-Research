import FQHEResearch.ChargedB02QHPairChain

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedB02PairScalar (κ : ℂ) :
    (h : ℕ)→Finset ℂ→(Fin h→ℂ)→ℂ
  | 0,_,_=>1
  | h+1,S,z=>4*κ*((chargedCenterProduct S).eval (z 0))^8*
    chargedB02PairScalar κ h (insert (z 0) S) (Fin.tail z)

noncomputable def chargedB02PairReadout (n : ℕ) :
    (h : ℕ)→(Fin h→ℂ)→
      MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ→
      MvPolynomial (Fin (n+1)) ℂ
  | 0,_,P=>P
  | h+1,z,P=>chargedB02PairReadout n h (Fin.tail z)
    (chargedPairReduction (chargedB02RemainingCount n h+1) (z 0) P)

theorem chargedB02PairReadout_C_mul (n h : ℕ) (z : Fin h→ℂ)
    (c : ℂ) (P : MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ) :
    chargedB02PairReadout n h z (MvPolynomial.C c*P)=MvPolynomial.C c*chargedB02PairReadout n h z P := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [chargedB02PairReadout]
    have he := chargedPairReduction_C_mul (chargedB02RemainingCount n h+1) (z 0) c P
    exact (congrArg (chargedB02PairReadout n h (Fin.tail z)) he).trans (ih (Fin.tail z) (chargedPairReduction (chargedB02RemainingCount n h+1) (z 0) P))

theorem chargedB02PairCenterSet_union {h : ℕ} (S : Finset ℂ) (z : Fin (h+1)→ℂ) :
    insert (z 0) S ∪ Finset.univ.image (Fin.tail z)=S∪Finset.univ.image z := by
  classical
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

/-- Exact repeated pair extraction including every scalar and W factor.
This proves the physical multi-center intermediate identity, before
specializing to the filled lowest CF shell. -/
theorem chargedB02PairReadout_physical {a : ℕ} (κ : ℂ) (n h : ℕ)
    (S : Finset ℂ) (z : Fin h→ℂ) (hz : Function.Injective z)
    (hS : ∀ i,z i∉S)
    (T : (Fin (chargedB02RemainingCount n h+1)→Fin 2 × Fin a)→ℂ)
    (hAlt : chargedTensorAlt T) :
    chargedB02PairReadout n h z
      (chargedProjectionLinear κ T (chargedWCross (chargedCenterProduct S)*
        ((chargedVandermonde : MvPolynomial (Fin (chargedB02RemainingCount n h+1)) ℂ)^2))) =
      MvPolynomial.C (chargedB02PairScalar κ h S z)*
        chargedProjectionLinear κ (chargedB02PairChain n h z T)
          (chargedWCross (chargedCenterProduct (S∪Finset.univ.image z))*
            ((chargedVandermonde : MvPolynomial (Fin (n+1)) ℂ)^2)) := by
  classical
  induction h generalizing S with
  | zero => simp [chargedB02PairReadout,chargedB02PairScalar,chargedB02PairChain,chargedB02RemainingCount]
  | succ h ih =>
    let w := z 0
    let U := chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T)
    have hw : w∉S := hS 0
    have hU : chargedTensorAlt U := chargedTensorAlt_contract _ (chargedTensorAlt_contract T hAlt _) _
    have hzt : Function.Injective (Fin.tail z) := by
      intro i j h
      exact Fin.succ_inj.mp (hz h)
    have hSt : ∀ i,Fin.tail z i∉insert w S := by
      intro i hm
      rcases Finset.mem_insert.mp hm with hm|hm
      · exact Fin.succ_ne_zero i (hz hm)
      · exact hS i.succ hm
    simp only [chargedB02PairReadout,chargedB02PairScalar,chargedB02PairChain]
    have he := chargedProjection_pair_center_step (n:=chargedB02RemainingCount n h) κ S w hw T hAlt
    have hr := congrArg (chargedB02PairReadout n h (Fin.tail z)) he
    refine hr.trans ?_
    rw [chargedB02PairReadout_C_mul]
    rw [ih (insert w S) (Fin.tail z) hzt hSt U hU,chargedB02PairCenterSet_union]
    dsimp only [w,U]
    rw [← mul_assoc,← map_mul]

end FQHEResearch
