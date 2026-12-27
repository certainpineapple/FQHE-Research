import FQHEResearch.ChargedPairSumReduction
import FQHEResearch.ChargedPairSpecializationRows
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.BigOperators

namespace FQHEResearch
open MvPolynomial
open scoped BigOperators

theorem chargedBasisRowAt_C_mul {a q : ℕ} (κ c : ℂ) (i : Fin (q+1))
    (r : Fin 2 × Fin a) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedBasisRowAt κ i r (C c*p)=C c*chargedBasisRowAt κ i r p :=
  chargedRowAt_mul_independent i _ _ _ _ (chargedPartial_C i c)

theorem chargedRowsApply_C_mul {a q : ℕ} (κ c : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) (l : List (Fin (q+1)))
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowsApply κ r l (C c*p)=C c*chargedRowsApply κ r l p := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedRowsApply,ih,chargedBasisRowAt_C_mul]

noncomputable def chargedRowsLinear {a q : ℕ} (κ : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) (l : List (Fin (q+1))) :
    MvPolynomial (Fin (q+1)) ℂ →ₗ[ℂ] MvPolynomial (Fin (q+1)) ℂ where
  toFun := chargedRowsApply κ r l
  map_add' p v := chargedRowsApply_add κ r l p v
  map_smul' c p := by
    simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
      chargedRowsApply_C_mul κ c r l p

theorem chargedRowsApply_finset_sum {a q : ℕ} {I : Type*} (κ : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) (l : List (Fin (q+1)))
    (S : Finset I) (p : I→MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowsApply κ r l (∑ i∈S,p i)=∑ i∈S,chargedRowsApply κ r l (p i) :=
  map_sum (chargedRowsLinear κ r l) p S

theorem chargedPairReduction_C_mul (q : ℕ) (w c : ℂ)
    (p : MvPolynomial (Fin (q+2)) ℂ) :
    chargedPairReduction q w (C c*p)=C c*chargedPairReduction q w p :=
  by
    change chargedPairSpecialize q w (chargedPairExtract 0 1 (C c*p)) = C c*chargedPairSpecialize q w (chargedPairExtract 0 1 p)
    simp only [chargedPairExtract,chargedPartial_mul,chargedPartial_C,zero_mul,zero_add,map_mul,rename_C,chargedPairSpecialize_C]

theorem chargedPairSpecialize_rows_tail {a q : ℕ} (κ w : ℂ)
    (r : Fin (q+3)→Fin 2 × Fin a) (l : List (Fin (q+1)))
    (p : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPairSpecialize (q+1) w (chargedRowsApply κ r (l.map (fun i : Fin (q+1)=>i.succ.succ)) p)=
      chargedRowsApply κ (fun i=>r i.succ.succ) l (chargedPairSpecialize (q+1) w p) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,chargedRowsApply,chargedBasisRowAt,
      chargedPairSpecialize_row_tail,ih]

theorem chargedPairReduction_rows {a q : ℕ} (κ w : ℂ)
    (r : Fin (q+3)→Fin 2 × Fin a) (l : List (Fin (q+1)))
    (p : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPairReduction (q+1) w
      (chargedRowsApply κ r (l.map (fun i : Fin (q+1)=>i.succ.succ)++[0,1]) p)=
      chargedRowsApply κ (fun i=>r i.succ.succ) l
        (chargedPairReduction (q+1) w
          (chargedBasisRowAt κ 0 (r 0) (chargedBasisRowAt κ 1 (r 1) p))) := by
  have hout : ∀ k∈l.map (fun i : Fin (q+1)=>i.succ.succ),k≠(0:Fin (q+3)) ∧ k≠1 := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    refine ⟨Fin.succ_ne_zero _,?_⟩
    intro he
    exact (Fin.succ_ne_zero i) (Fin.succ_inj.mp he)
  change chargedPairSpecialize (q+1) w (chargedPairExtract 0 1 _) =
    chargedRowsApply κ (fun i=>r i.succ.succ) l
      (chargedPairSpecialize (q+1) w (chargedPairExtract 0 1 _))
  rw [chargedPairExtract_ordered_pair κ 0 1 r _ hout,
    chargedPairSpecialize_rows_tail]

def chargedPairSuffixEquiv (I : Type*) (q : ℕ) :
    (Fin q→I) × (I×I) ≃ (Fin (q+2)→I) where
  toFun x := Fin.cons x.2.2 (Fin.cons x.2.1 x.1)
  invFun v := (Fin.tail (Fin.tail v),(v 1,v 0))
  left_inv x := by rcases x with ⟨u,j,i⟩; simp
  right_inv v := by
    change Fin.cons (v 0) (Fin.cons (v 1) (Fin.tail (Fin.tail v)))=v
    have h : Fin.cons (v 1) (Fin.tail (Fin.tail v))=Fin.tail v := by
      exact Fin.cons_self_tail (Fin.tail v)
    rw [h,Fin.cons_self_tail]

theorem chargedPairSuffix_sum {I R : Type*} [Fintype I] [AddCommMonoid R]
    (q : ℕ) (F : (Fin (q+2)→I)→R) :
    (∑ r,F r)=∑ u : Fin q→I, ∑ j : I, ∑ i : I,F (Fin.cons i (Fin.cons j u)) := by
  classical
  calc
    _ = ∑ x : (Fin q→I) × (I×I), F (chargedPairSuffixEquiv I q x) := by
      symm
      exact Fintype.sum_equiv (chargedPairSuffixEquiv I q) _ _ (fun x=>rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type (fun x=>F (chargedPairSuffixEquiv I q x))]
      apply Finset.sum_congr rfl
      intro u hu
      change (∑ y : I×I,F (Fin.cons y.2 (Fin.cons y.1 u))) = _
      rw [Fintype.sum_prod_type (fun x : I×I=>F (Fin.cons x.2 (Fin.cons x.1 u)))]

/-- Exact physical N→N−2 recurrence for arbitrary alternating tensor.
l is only an enumeration of all remaining particle labels. -/
theorem chargedProjection_pair_recurrence_of_list {a q : ℕ} (κ w : ℂ)
    (T : (Fin (q+3)→Fin 2 × Fin a)→ℂ) (hAlt : chargedTensorAlt T)
    (l : List (Fin (q+1))) (hn : l.Nodup) (hall : ∀ i,i∈l)
    (hnFull : (l.map (fun i : Fin (q+1)=>i.succ.succ)++[0,1]).Nodup)
    (hallFull : ∀ i : Fin (q+3), i∈l.map (fun i : Fin (q+1)=>i.succ.succ)++[0,1]) :
    chargedPairReduction (q+1) w
      (chargedProjectionLinear κ T ((chargedVandermonde : MvPolynomial (Fin (q+3)) ℂ)^2)) =
    C (4*κ)*chargedProjectionLinear κ
      (chargedContract (chargedEvalCovector 1 w) (chargedContract (chargedEvalCovector 0 w) T))
      (chargedReducedInput (q+1) w) := by
  classical
  rw [chargedProjectionLinear_eq_ordered_rows κ T _ hnFull hallFull]
  simp only [map_sum,chargedPairReduction_C_mul,chargedPairReduction_rows]
  rw [chargedPairSuffix_sum]
  have he : (fun r : Fin (q+1)→Fin 2 × Fin a =>
       ∑ j : Fin 2 × Fin a, ∑ i : Fin 2 × Fin a,
         (C (T (Fin.cons i (Fin.cons j r)))*
          chargedRowsApply κ r l
            (chargedPairReduction (q+1) w
              (chargedBasisRowAt κ 0 i
                (chargedBasisRowAt κ 1 j
                  ((chargedVandermonde : MvPolynomial (Fin (q+3)) ℂ)^2)))))) =
       fun r=> chargedRowsApply κ r l
          (∑ j : Fin 2 × Fin a,∑ i : Fin 2 × Fin a,
            (C (T (Fin.cons i (Fin.cons j r)))*chargedOrderedPairValue (q+1) κ w i j)) := by
    funext r
    simp only [Fin.cons_succ,Fin.cons_zero,chargedOrderedPairValue,
      chargedRowsApply_finset_sum,chargedRowsApply_C_mul]
  calc
    _ = ∑ r : Fin (q+1)→Fin 2 × Fin a, chargedRowsApply κ r l
        (∑ j : Fin 2 × Fin a,∑ i : Fin 2 × Fin a,
          (C (T (Fin.cons i (Fin.cons j r)))*chargedOrderedPairValue (q+1) κ w i j)) := by
      exact congrArg (fun f : (Fin (q+1)→Fin 2 × Fin a)→MvPolynomial (Fin (q+1)) ℂ =>
        ∑ r,f r) he
    _ = _ := by
      simp_rw [chargedOrderedPair_sum_reduction κ w T (chargedTensorAlt_to_head T hAlt),
        chargedRowsApply_C_mul]
      rw [chargedProjectionLinear_eq_ordered_rows κ _ l hn hall,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      simp [map_mul]
      <;> ring

end FQHEResearch
