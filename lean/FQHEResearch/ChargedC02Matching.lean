import FQHEResearch.ChargedC02Extract

/-! Double residues are nonzero precisely when the tail is detected. -/

open Polynomial
namespace FQHEResearch.ChargedC02
open ChargedC01 JainA05LocalRows
noncomputable section

variable {n r p : ℕ} {S : Finset ℂ} {t : Args r}

theorem sample_head (Y : Fin (n+1) → Row) (A : Probe) (Z : Fin n → Probe)
    (h : ∀ i : Fin n, A (Y i.succ) = 0) :
    sample Y (Fin.cons A Z) = A (Y 0) * sample (fun i => Y i.succ) Z := by
  rw [sample,Matrix.det_succ_column_zero,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp [sample,Matrix.submatrix,Fin.succAbove_zero]
  intro b _ hb
  cases b using Fin.cases with
  | zero => exact False.elim (hb rfl)
  | succ j => simp [h j]

def weight (p : ℕ) (S : Finset ℂ) (t : Args r) (i : Fin r) (u : Args r) :=
  eval (t i) (chargedCenterProduct (omitPoint S t (some i))) *
    eval (t i) (insertions p t u (some i))

theorem weight_reg (p : ℕ) (S : Finset ℂ) (t : Args r) (i : Fin r) :
    Regular (weight p S t i) := by
  let E : ℂ[X] →ₗ[ℂ] ℂ := { toFun := fun f => eval (t i) f,
                             map_add' := fun _ _ => eval_add,
                             map_smul' := fun c f => by simp [Algebra.smul_def] }
  exact (reg_const _).mul ((insertion_family p t _).regular E)

theorem weight_ne (p : ℕ) (S : Finset ℂ) (ht : Function.Injective t) (i : Fin r) :
    weight p S t i 0 ≠ 0 := by
  classical
  apply mul_ne_zero (chargedCenterProduct_eval_ne_zero_off _ _ (Finset.not_mem_erase _ _))
  rw [insertions,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  by_cases h : i = j
  · simp [h]
  simp [h,sub_ne_zero.mpr (ht.ne h)]

def twoMarks (n : ℕ) : Marks (n+1) 2 :=
  Fin.cons (some 0) (Fin.cons (some 1) (fun _ => none))

theorem two_distinct : Distinct (twoMarks n) := by
  intro i a b
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) a <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) b <;>
    simp [twoMarks] <;> rintro rfl <;> simp

def extendRows (d : Fin n → Row) : Fin (n+2) → Row := Fin.cons 0 (Fin.cons 0 d)

theorem matching {t : Args 2} (ht : Function.Injective t) (hs : ∀ i, t i ∈ S)
    (d : Fin n → Row) (Z : Fin n → Probe)
    (hd : sample (fun i => cleared p S t 0 none (d i)) Z ≠ 0) :
    residue p S t (twoMarks n) (extendRows d) (t 0) (valueB (t 1)) Z ≠ 0 := by
  let Y (u : Args 2) (a : Fin (n+2)) :=
    cleared p S t u (twoMarks n a) (extendRows d a)
  let D (u : Args 2) (i : Fin n) := cleared p S t u none (d i)
  let g (u : Args 2) := gauge p t u Finset.univ *
    (weight p S t 0 u * (weight p S t 1 u * sample (D u) Z))
  have hg : Regular g := (gauge_reg ..).mul ((weight_reg ..).mul
    ((weight_reg ..).mul (sample_reg D (fun _ => cleared_family ..) Z)))
  have he (u : Args 2) :
      gauge p t u Finset.univ * sample (Y u)
        (Fin.cons (valueB (t 0)) (Fin.cons (valueB (t 1)) Z)) = (∏ i, u i) * g u := by
    rw [sample_head,sample_head]
    · simp only [Y,extendRows,twoMarks,Fin.cons_zero,Fin.cons_succ,marked_value,
        g,D,weight,Fin.prod_univ_two]
      ring
    · intro i
      exact outside_value (show t 1 ∈ omitPoint S t none from hs 1) _
    · intro i
      apply outside_value
      apply outside ht (hs 0)
      cases i using Fin.cases <;> simp [twoMarks]
  unfold residue
  rw [funext he,jet_top hg]
  exact mul_ne_zero (gauge_ne p ht _) (mul_ne_zero (weight_ne p S ht 0)
    (mul_ne_zero (weight_ne p S ht 1) hd))

end
end FQHEResearch.ChargedC02
