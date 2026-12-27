import FQHEResearch.ChargedB02QHPhysicalReadout
import FQHEResearch.ChargedB02HighCombination
import FQHEResearch.ChargedMvEvalFaithful

namespace FQHEResearch
open Polynomial
open scoped BigOperators

theorem chargedB02HighPoly_eval {b c : ℕ} (r : Fin b→Fin c) (z : Fin b→ℂ) :
    MvPolynomial.eval z (chargedB02HighPoly r)=
      (Matrix.of (fun (i j : Fin b)=>(z j)^(r i).val)).det := by
  classical
  simp only [chargedB02HighPoly,Matrix.det_apply,Units.smul_def,zsmul_eq_mul,map_sum,map_mul,map_prod,Matrix.of_apply,map_pow,MvPolynomial.eval_X,map_intCast] <;> rfl

theorem chargedB02Delta_nonzero (q : ℕ) :
    (chargedVandermonde : MvPolynomial (Fin q) ℂ)≠0 := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin q) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ q
  unfold chargedVandermonde
  apply Finset.prod_ne_zero_iff.mpr
  intro e he
  exact sub_ne_zero.mpr (fun h=>(Finset.mem_filter.mp he).2.ne (MvPolynomial.X_injective h.symm))

theorem chargedB02Delta_eval_ne_zero_iff {q : ℕ} (z : Fin q→ℂ) :
    MvPolynomial.eval z (chargedVandermonde : MvPolynomial (Fin q) ℂ)≠0 ↔ Function.Injective z := by
  classical
  simp only [chargedVandermonde,map_prod,chargedDifference,map_sub,MvPolynomial.eval_X]
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h i j he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij|hji
    · exact h (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩) (sub_eq_zero.mpr he.symm)
    · exact h (j,i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji⟩) (sub_eq_zero.mpr he)
  · intro h e he
    exact sub_ne_zero.mpr (fun hh=>(Finset.mem_filter.mp he).2.ne (h hh.symm))

theorem chargedB02HighCombination_distinct {b c : ℕ} (f : chargedB02HighIndex b c→ℂ) (hf : f≠0) :
    ∃ z : Fin b→ℂ,Function.Injective z∧MvPolynomial.eval z (chargedB02HighCombination f)≠0 := by
  classical
  letI : NoZeroDivisors (MvPolynomial (Fin b) ℂ) := finiteMvPolynomial_noZeroDivisors ℂ b
  have hP : chargedB02HighCombination f≠0 := by
    intro h
    apply hf
    apply chargedB02HighCombination_injective
    rw [h]
    simp [chargedB02HighCombination]
  have hn := mul_ne_zero (chargedB02Delta_nonzero b) hP
  have he : ∃ z : Fin b→ℂ,
      MvPolynomial.eval z (chargedVandermonde*chargedB02HighCombination f)≠0 := by
    by_contra h
    push_neg at h
    exact hn (chargedMv_eval_zero _ h)
  obtain ⟨z,hz⟩ := he
  rw [map_mul] at hz
  exact ⟨z,(chargedB02Delta_eval_ne_zero_iff z).mp (fun h=>hz (by rw [h,zero_mul])),
    fun h=>hz (by rw [h,mul_zero])⟩

theorem chargedB02FreshTuple (q : ℕ) (S : Finset ℂ) :
    ∃ Z : Fin q→ℂ,Function.Injective Z∧∀ i,Z i∉S := by
  classical
  letI : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k : ℂ)) (by
    intro a b h; change (a:ℂ)=(b:ℂ) at h; exact_mod_cast h)
  induction q generalizing S with
  | zero => exact ⟨Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ q ih =>
    obtain ⟨w,hw⟩ := S.finite_toSet.exists_not_mem
    obtain ⟨Z,hZ,hS⟩ := ih (insert w S)
    refine ⟨Fin.cons w Z,?_,?_⟩
    · intro i j he
      revert he
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro; rfl
      · intro j he
        exact False.elim (hS j (Finset.mem_insert.mpr (Or.inl he.symm)))
      · intro i he
        exact False.elim (hS i (Finset.mem_insert.mpr (Or.inl he)))
      · intro i j he
        exact Fin.succ_inj.mpr (hZ he)
    · intro i
      refine Fin.cases hw ?_ i
      intro j hj
      exact hS j (Finset.mem_insert.mpr (Or.inr hj))

theorem chargedB02PairScalar_ne_zero (κ : ℂ) (hκ : κ≠0) (h : ℕ)
    (S : Finset ℂ) (z : Fin h→ℂ) (hz : Function.Injective z) (hS : ∀ i,z i∉S) :
    chargedB02PairScalar κ h S z≠0 := by
  classical
  induction h generalizing S with
  | zero => simp [chargedB02PairScalar]
  | succ h ih =>
    have hw : (chargedCenterProduct S).eval (z 0)≠0 := by
      rw [chargedCenterProduct_eval]
      exact Finset.prod_ne_zero_iff.mpr
        (fun v hv=>sub_ne_zero.mpr (fun he=>hS 0 (he.symm ▸ hv)))
    have ht : Function.Injective (Fin.tail z) := by
      intro i j hh
      exact Fin.succ_inj.mp (hz hh)
    have hSt : ∀ i,Fin.tail z i∉insert (z 0) S := by
      intro i hi
      rcases Finset.mem_insert.mp hi with he|he
      · exact Fin.succ_ne_zero i (hz he)
      · exact hS i.succ he
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hκ) (pow_ne_zero _ hw))
      (ih (insert (z 0) S) (Fin.tail z) ht hSt)

theorem chargedB02WCross_eval_nonzero {q : ℕ} (S : Finset ℂ) (Z : Fin (q+1)→ℂ)
    (hZ : Function.Injective Z) (hS : ∀ i,Z i∉S) :
    MvPolynomial.eval Z (chargedWCross (chargedCenterProduct S)*
      (chargedVandermonde : MvPolynomial (Fin (q+1)) ℂ)^2)≠0 := by
  classical
  rw [map_mul,map_pow]
  apply mul_ne_zero _ (pow_ne_zero _ ((chargedB02Delta_eval_ne_zero_iff Z).mpr hZ))
  simp only [chargedWCross,map_prod,map_pow,chargedB02Lift_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply pow_ne_zero
  rw [chargedCenterProduct_eval]
  exact Finset.prod_ne_zero_iff.mpr (fun w hw=>sub_ne_zero.mpr (fun h=>hS i (h.symm ▸ hw)))

theorem chargedB02Vandermonde_numeric_nonzero {q : ℕ} (z : Fin q→ℂ) (hz : Function.Injective z) :
    (Matrix.vandermonde z).det≠0 := by
  classical
  rw [Matrix.det_vandermonde]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h=>(Finset.mem_Ioi.mp hj).ne (hz h.symm))

end FQHEResearch
