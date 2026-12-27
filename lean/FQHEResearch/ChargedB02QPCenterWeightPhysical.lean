import FQHEResearch.ChargedB02QPScalarCrossBridge
import FQHEResearch.ChargedB02DistinctCenterNonzero

namespace FQHEResearch
open Polynomial
open scoped BigOperators

/-- Prefix plus empty base is exactly the original trimer-center
tuple, with only the canonical Fin cast 0+h=h. -/
theorem chargedQPGroupCenters_empty (h : ℕ) (z : Fin h→ℂ) (i : Fin (0+h)) :
    chargedQPGroupCenters 0 h z (Fin.elim0 : Fin 0→ℂ) i=
      z (Fin.cast (Nat.zero_add h) i) := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      simp only [chargedQPGroupCenters,Fin.cons_succ,ih,Fin.tail] <;> rfl

/-- Prefix plus actual final trimer center is exactly the all-trimer
center tuple, without adding a spectator. -/
theorem chargedQPGroupCenters_last (h : ℕ) (z : Fin (h+1)→ℂ) (i : Fin (1+h)) :
    chargedQPGroupCenters 1 h (fun j=>z j.castSucc) (fun _=>z (Fin.last h)) i=
      z (Fin.cast (by omega : 1+h=h+1) i) := by
  induction h with
  | zero =>
    have hi : i=0 := by apply Fin.ext; have hv := i.isLt; change i.val=0; omega
    subst i
    rfl
  | succ h ih =>
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      have ht : Fin.tail (fun i : Fin (h+1)=>z i.castSucc)=
        (fun i : Fin h=>(Fin.tail z) i.castSucc) := by funext i; rfl
      have hl : z (Fin.last (h+1))=(Fin.tail z) (Fin.last h) := rfl
      simp only [chargedQPGroupCenters,Fin.cons_succ,ht,hl]
      rw [ih]
      rfl

theorem chargedQPGroupCenters_origin (c h : ℕ) (z : Fin h→ℂ) (v : Fin c→ℂ)
    (i : Fin (c+h)) :
    (∃ j,z j=chargedQPGroupCenters c h z v i)∨
      (∃ j,v j=chargedQPGroupCenters c h z v i) := by
  induction h with
  | zero => exact Or.inr ⟨i,rfl⟩
  | succ h ih =>
    refine Fin.cases ?_ ?_ i
    · exact Or.inl ⟨0,rfl⟩
    · intro j
      rcases ih (Fin.tail z) j with ⟨k,hk⟩|⟨k,hk⟩
      · exact Or.inl ⟨k.succ,hk⟩
      · exact Or.inr ⟨k,hk⟩

theorem chargedQPGroupCenters_injective (c h : ℕ) (z : Fin h→ℂ) (v : Fin c→ℂ)
    (hz : Function.Injective z) (hv : Function.Injective v) (hcross : ∀ i j,z i≠v j) :
    Function.Injective (chargedQPGroupCenters c h z v) := by
  induction h with
  | zero => exact hv
  | succ h ih =>
    intro i j he
    revert he
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · intro; rfl
    · intro j he
      rcases chargedQPGroupCenters_origin c h (Fin.tail z) v j with ⟨k,hk⟩|⟨k,hk⟩
      · exact False.elim (Fin.succ_ne_zero k (hz (hk.trans he.symm)))
      · exact False.elim (hcross 0 k (he.trans hk.symm))
    · intro i he
      rcases chargedQPGroupCenters_origin c h (Fin.tail z) v i with ⟨k,hk⟩|⟨k,hk⟩
      · exact False.elim (Fin.succ_ne_zero k (hz (hk.trans he)))
      · exact False.elim (hcross 0 k (he.symm.trans hk.symm))
    · intro i j he
      exact Fin.succ_inj.mpr (ih (Fin.tail z)
        (fun i j hh=>Fin.succ_inj.mp (hz hh)) (fun i j=>hcross i.succ j) he)

noncomputable def chargedQPWeightAt {c : ℕ} (z : Fin c→ℂ) (b : Fin c→ℝ) (w : ℂ) : ℝ := by
  classical
  exact if h : ∃ i,z i=w then b (Classical.choose h) else 0

theorem chargedQPWeightAt_eval {c : ℕ} (z : Fin c→ℂ) (b : Fin c→ℝ)
    (hz : Function.Injective z) (i : Fin c) :
    chargedQPWeightAt z b (z i)=b i := by
  classical
  unfold chargedQPWeightAt
  have he : ∃ j,z j=z i := ⟨i,rfl⟩
  rw [dif_pos he,hz (Classical.choose_spec he)]

theorem chargedQPWeightAt_sum {c : ℕ} (z : Fin c→ℂ) (b : Fin c→ℝ)
    (hz : Function.Injective z) :
    (∑ w∈Finset.univ.image z,(chargedQPWeightAt z b w:ℂ))=∑ i,(b i:ℂ) := by
  classical
  rw [Finset.sum_image (fun i hi j hj h=>hz h)]
  simp only [chargedQPWeightAt_eval z b hz]

theorem chargedQPGroupWeights_sum (c h : ℕ) (b : Fin c→ℝ) :
    (∑ i,chargedQPGroupWeights c h b i)=(h:ℝ)*(9/11)+∑ i,b i := by
  induction h with
  | zero => simp [chargedQPGroupWeights]
  | succ h ih =>
    let g : Fin ((c+h)+1)→ℝ := chargedQPGroupWeights c (h+1) b
    change (∑ i,g i)=_
    rw [Fin.sum_univ_succ g]
    change (9/11:ℝ)+(∑ i : Fin (c+h),chargedQPGroupWeights c h b i)=_
    rw [ih]
    push_cast
    ring

/-- Exact all-trimer scalar times center Δ²; every pair of centers has
power 2·3·3+2=20. The sole finite cast is the center-index equivalence. -/
theorem chargedQPAllTrimerScalar_cross (h : ℕ) (z : Fin (h+1)→ℂ) :
    chargedQPAllTrimerScalar h z 1*
      (Matrix.vandermonde (chargedQPGroupCenters 1 h (fun i=>z i.castSucc)
        (fun _=>z (Fin.last h)))).det^2=
      (132^(h+1):ℂ)*∏ i : Fin (h+1),∏ j : Fin (h+1),if i<j then (z j-z i)^20 else 1 := by
  classical
  rw [chargedQPAllTrimerScalar_list]
  unfold chargedQPTrimerGroups
  rw [chargedQPListScalar_one_ofFn]
  let g : Fin (h+1)→ChargedQPGroup := fun i=>⟨z i,3,132⟩
  change ((∏ i : Fin (h+1),(g i).factor)*
      (∏ i : Fin (h+1),∏ j : Fin (h+1),
        if i<j then ((g j).center-(g i).center)^(2*(g i).size*(g j).size) else 1))*
      (Matrix.vandermonde (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h)))).det^2=_
  let e : Fin (1+h)≃Fin (h+1) := finCongr (by omega)
  have he : Matrix.vandermonde (chargedQPGroupCenters 1 h (fun i=>z i.castSucc) (fun _=>z (Fin.last h))) =
      (Matrix.vandermonde z).submatrix e e := by
    ext i j
    simp only [Matrix.vandermonde_apply,Matrix.submatrix_apply,chargedQPGroupCenters_last] <;> rfl
  rw [he,Matrix.det_submatrix_equiv_self,mul_assoc,chargedQPGroupCross_times_vandermonde_sq]
  simp [g]

end FQHEResearch
