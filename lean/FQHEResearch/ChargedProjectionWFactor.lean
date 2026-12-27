import FQHEResearch.ChargedWFactorRows
import FQHEResearch.ChargedRowMixtureTensor
import FQHEResearch.ChargedFullPairRecurrence
import Mathlib.Data.List.FinRange

namespace FQHEResearch
open Polynomial
open scoped BigOperators

noncomputable def chargedBasisLinear {a q : ℕ} (κ : ℂ) (i : Fin (q+1))
    (r : Fin 2 × Fin a) :
    MvPolynomial (Fin (q+1)) ℂ→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ where
  toFun := chargedBasisRowAt κ i r
  map_add' p v := chargedBasisRowAt_add κ i r p v
  map_smul' c p := by
    simpa only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq] using
      chargedBasisRowAt_C_mul κ c i r p

noncomputable def chargedWRowLinear {d q : ℕ} (κ : ℂ) (W : ℂ[X])
    (i : Fin (q+1)) (r : Fin 2 × Fin d) :
    MvPolynomial (Fin (q+1)) ℂ→ₗ[ℂ]MvPolynomial (Fin (q+1)) ℂ where
  toFun := chargedRowFG κ i (W*chargedBasisF r) (W*chargedBasisG r)
  map_add' p v := chargedRowAt_add i _ _ p v
  map_smul' c p := by
    simp only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq]
    unfold chargedRowFG
    exact chargedRowAt_mul_independent i _ _ _ _ (chargedPartial_C i c)

theorem chargedMixRows_basis {a d q : ℕ} (κ : ℂ) (W : ℂ[X]) (ha : W.natDegree+d≤a) :
    chargedMixRows (chargedBlockMatrix (chargedMultiplyMatrix W : Fin a→Fin d→ℂ))
      (fun i : Fin (q+1)=>chargedBasisLinear κ i) = fun i=>chargedWRowLinear κ W i := by
  classical
  funext i v
  apply LinearMap.ext
  intro p
  change (∑ r : Fin 2 × Fin a, (chargedBlockMatrix (chargedMultiplyMatrix W) r v •
    chargedBasisLinear κ i r)) p = _
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq]
  exact chargedW_mix_row κ W ha i v p

def chargedListLinearApply {I V : Type*} [AddCommMonoid V] [Module ℂ V]
    (L : I→V→ₗ[ℂ]V) : List I→V→V
  | [],p => p
  | i::l,p => L i (chargedListLinearApply L l p)

theorem chargedListLinearApply_map {I J V : Type*} [AddCommMonoid V] [Module ℂ V]
    (L : I→V→ₗ[ℂ]V) (f : J→I) (l : List J) (p : V) :
    chargedListLinearApply L (l.map f) p=chargedListLinearApply (fun j=>L (f j)) l p := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,chargedListLinearApply,ih]

theorem chargedOrderedLinear_finRange {I V : Type*} [AddCommMonoid V] [Module ℂ V]
    (q : ℕ) (L : Fin q→I→V→ₗ[ℂ]V) (r : Fin q→I) (p : V) :
    chargedOrderedLinear q L r p =
      chargedListLinearApply (fun i=>L i (r i)) (List.finRange q) p := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.finRange_succ_eq_map]
    simp only [chargedOrderedLinear,LinearMap.comp_apply,chargedListLinearApply,
      chargedListLinearApply_map]
    congr 1
    exact ih (fun i=>L i.succ) (Fin.tail r)

theorem chargedListLinearApply_basis {a q : ℕ} (κ : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) (l : List (Fin (q+1))) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedListLinearApply (fun i=>chargedBasisLinear κ i (r i)) l p=chargedRowsApply κ r l p := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedListLinearApply,chargedRowsApply,ih] <;> rfl

theorem chargedListLinearApply_W {d q : ℕ} (κ : ℂ) (W : ℂ[X])
    (r : Fin (q+1)→Fin 2 × Fin d) (l : List (Fin (q+1))) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedListLinearApply (fun i=>chargedWRowLinear κ W i (r i)) l p=
      chargedWRowsApply κ W r l p := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedListLinearApply,chargedWRowsApply,ih] <;> rfl

theorem chargedProjection_W_factor {a d q : ℕ} (κ : ℂ) (W : ℂ[X])
    (ha : W.natDegree+d≤a)
    (Q : (Fin (q+1)→Fin 2 × Fin d)→ℂ) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedProjectionLinear κ
      (chargedTensorTransform (chargedBlockMatrix (chargedMultiplyMatrix W : Fin a→Fin d→ℂ))
        (q+1) Q) (chargedWCross W*p) =
      chargedWCross W * ∑ r : Fin (q+1)→Fin 2 × Fin d,
        (MvPolynomial.C (Q r)*chargedClearedRowsApply κ W (C (7/2)*W.derivative)
          r (List.finRange (q+1)) p) := by
  classical
  rw [chargedProjectionLinear_eq_ordered_rows κ _ (List.finRange (q+1))
    (List.nodup_finRange _) (by intro i; simp)]
  let M := chargedBlockMatrix (chargedMultiplyMatrix W : Fin a→Fin d→ℂ)
  let L := fun i : Fin (q+1)=>chargedBasisLinear (a:=a) κ i
  change (∑ u : Fin (q+1)→Fin 2 × Fin a,
    (MvPolynomial.C (chargedTensorTransform M (q+1) Q u)*
      chargedRowsApply κ u (List.finRange (q+1)) (chargedWCross W*p))) = _
  have he (u : Fin (q+1)→Fin 2 × Fin a) :
      chargedRowsApply κ u (List.finRange (q+1)) (chargedWCross W*p) =
        chargedOrderedLinear (q+1) L u (chargedWCross W*p) := by
    rw [chargedOrderedLinear_finRange,chargedListLinearApply_basis]
  simp only [he]
  have hmix := chargedTensorTransform_ordered_sum M (q+1) L Q (chargedWCross W*p)
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq] at hmix
  rw [hmix]
  have hm : chargedMixRows M L=fun i : Fin (q+1)=>chargedWRowLinear κ W i :=
    chargedMixRows_basis κ W ha
  rw [hm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [chargedOrderedLinear_finRange,chargedListLinearApply_W,chargedWRowsApply_cross]
  change MvPolynomial.C (Q r)*(chargedWCross W*
      chargedClearedRowsApply κ W (C (7/2)*W.derivative) r (List.finRange (q+1)) p) = _
  ring

end FQHEResearch
