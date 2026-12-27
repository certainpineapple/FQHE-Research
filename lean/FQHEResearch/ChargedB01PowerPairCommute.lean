import FQHEResearch.ChargedB01PowerPairExtract
import FQHEResearch.ChargedB01PowerBasis
import FQHEResearch.ChargedPairSpecializationRows

namespace FQHEResearch
open MvPolynomial

/-- Raw derivative readout. Dividing by (p−1)! would give the
paper's Taylor coefficient; injectivity uses its nonzero multiple. -/
noncomputable def chargedPowerPairReduction (p q : ℕ) (w : ℂ) :
    MvPolynomial (Fin (q+2)) ℂ→ₗ[ℂ]MvPolynomial (Fin q) ℂ where
  toFun H := chargedPairSpecialize q w (chargedPowerDiff 1 (p-1) H)
  map_add' H K := by simp only [chargedPowerDiff_add,map_add]
  map_smul' c H := by
    simp only [Algebra.smul_def,RingHom.id_apply,MvPolynomial.algebraMap_eq,
      chargedPowerDiff_Cmul,map_mul,chargedPairSpecialize_C]

theorem chargedPowerPairReduction_Cmul (p q : ℕ) (w c : ℂ)
    (H : MvPolynomial (Fin (q+2)) ℂ) :
    chargedPowerPairReduction p q w (C c*H)=C c*chargedPowerPairReduction p q w H := by
  change chargedPairSpecialize q w (chargedPowerDiff 1 (p-1) (C c*H))=_
  rw [chargedPowerDiff_Cmul,map_mul,chargedPairSpecialize_C]
  rfl

theorem chargedPowerDiff_rowAt_other {q : ℕ} (j k : Fin (q+1)) (hne : k≠j)
    (r : ℕ) (A B : Polynomial ℂ) (H : MvPolynomial (Fin (q+1)) ℂ) :
    chargedPowerDiff j r (chargedRowAt k A B H)=
      chargedRowAt k A B (chargedPowerDiff j r H) := by
  induction r generalizing H with
  | zero => rfl
  | succ r ih =>
    simp only [chargedPowerDiff,chargedPartial_rowAt_other j k hne,ih]

theorem chargedPowerPairReduction_row_tail {q : ℕ} (p : ℕ) (w : ℂ) (i : Fin (q+1))
    (A B : Polynomial ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPowerPairReduction p (q+1) w (chargedRowAt i.succ.succ A B H)=
      chargedRowAt i A B (chargedPowerPairReduction p (q+1) w H) := by
  have hne : i.succ.succ≠(1:Fin (q+3)) := by
    intro h
    exact Fin.succ_ne_zero i (Fin.succ_inj.mp h)
  change chargedPairSpecialize (q+1) w (chargedPowerDiff 1 (p-1) (chargedRowAt i.succ.succ A B H))=_
  rw [chargedPowerDiff_rowAt_other 1 i.succ.succ hne,chargedPairSpecialize_row_tail]
  rfl

theorem chargedPowerPairReduction_rows_tail {I : Type*} {q : ℕ}
    (p : ℕ) (A B : I→Polynomial ℂ) (r : Fin (q+3)→I) (l : List (Fin (q+1)))
    (w : ℂ) (H : MvPolynomial (Fin (q+3)) ℂ) :
    chargedPowerPairReduction p (q+1) w
      (chargedQPSecondRowsApply A B (fun _=>0) r (l.map (fun i : Fin (q+1)=>i.succ.succ)) H)=
      chargedQPSecondRowsApply A B (fun _=>0) (fun i=>r i.succ.succ) l
        (chargedPowerPairReduction p (q+1) w H) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,chargedQPSecondRowsApply,chargedSecondRowAt_zero_C,
      chargedPowerPairReduction_row_tail,ih]

end FQHEResearch
