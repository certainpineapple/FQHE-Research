import FQHEResearch.ChargedB06Character
import FQHEResearch.ChargedB03Decomposition

/-! The chosen no-correction lifts are weight vectors. The two
coordinates of a first-order row have degrees differing by one,
and each missing orbital reverses its weight contribution. -/

open Polynomial
namespace FQHEResearch.ChargedB06.Shell
open JainA05RankStability.Exterior JainA05LocalRows

def grade : Orbital → ℕ
  | .inl i => i.val+1
  | .inr j => j.val

def slotGrade (t : Slot) := if t.1 = 0 then t.2.val+1 else t.2.val

theorem grade_support (o : Orbital) (t : Slot) (h : row 0 o t ≠ 0) :
    slotGrade t = grade o := by
  cases o with
  | inl i =>
    by_cases h₁ : t = (0,i.castSucc)
    · rw [h₁]; rfl
    by_cases h₂ : t = (1,i.succ)
    · rw [h₂]; rfl
    simp [row,chargedB02LowRow,h₁,h₂] at h
  | inr i =>
    simp only [row,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,chargedB02HighRow] at h
    split at h
    next hi =>
      by_cases he : t = (1,⟨i.val,hi⟩)
      · subst t; rfl
      simp [he] at h
    next hi =>
      by_cases he : t = (0,Fin.last 4)
      · rw [he]; change 5 = i.val; omega
      simp only [if_neg he] at h
      exact (h rfl).elim

theorem grade_basis (κ c : ℂ) (t : Slot) : RowGrade (powerBasis κ c t) (slotGrade t) := by
  have hb (k : ℕ) (h : (chargedPowerBasisB t).coeff k ≠ 0) : k = slotGrade t := by
    by_cases he : t.1 = 0 <;>
      simpa [chargedPowerBasisB,chargedPhysicalRowB,chargedBasisF,chargedBasisG,
        he,← pow_succ',coeff_X_pow,slotGrade] using h
  refine ⟨?_,hb⟩
  intro k hk
  change (C κ * chargedBasisF t - C c * derivative (chargedPowerBasisB t)).coeff k ≠ 0 at hk
  by_contra h
  have hf : (chargedBasisF t).coeff k = 0 := by
    by_cases he : t.1 = 0
    · have ht : k ≠ t.2.val := by intro hz; exact h (by simp [hz,slotGrade,he])
      simp [chargedBasisF,he,coeff_X_pow,ht]
    · simp [chargedBasisF,he]
  have hg : (chargedPowerBasisB t).coeff (k+1) = 0 := not_ne_iff.mp (mt (hb _) h)
  exact hk (by rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_derivative,hf,hg]; ring)

theorem grade_rows {p : ℕ} (hp : 1 ≤ p) (s : Holes) (i : Fin 8) :
    RowGrade (Exciton.rows (q:=7) (m:=3) hp (by decide) (matrix 0 s) i) (grade (tuple s i)) := by
  rw [Exciton.rows,literalRow_expansion]
  constructor <;> intro k hk <;> by_contra hn <;> apply hk <;>
    simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,finset_sum_coeff,coeff_smul] <;>
    apply Finset.sum_eq_zero <;> intro t _ <;> by_cases ht : matrix 0 s i t = 0
  · rw [ht,zero_smul]
  · rw [← grade_support _ _ ht] at hn
    exact smul_eq_zero_of_right _ (not_ne_iff.mp (mt ((grade_basis _ _ _).1 _) hn))
  · rw [ht,zero_smul]
  · rw [← grade_support _ _ ht] at hn
    exact smul_eq_zero_of_right _ (not_ne_iff.mp (mt ((grade_basis _ _ _).2 _) hn))

theorem grade_total (s : Holes) :
    (40:ℤ) - 2*(∑ i, (grade (tuple s i):ℤ)) = weight s := by
  have h : ∑ i, deficit (tuple s i) = ∑ a ∈ occupied s, deficit a := by
    conv_rhs => rw [← Finset.sum_attach]
    exact (order s).sum_comp (fun i => deficit i.val)
  have hd (o : Orbital) : deficit o = 2*(grade o:ℤ)-5 := by cases o <;> simp [deficit,grade]; ring
  have hs : weight s + ∑ a ∈ occupied s, deficit a = 0 := by
    rw [weight,occupied,Finset.sum_add_sum_compl]
    decide
  rw [← h] at hs
  simp only [hd,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hs
  omega

end FQHEResearch.ChargedB06.Shell
