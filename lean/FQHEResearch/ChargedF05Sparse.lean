import FQHEResearch.ChargedF05Bridge

/-! The two left covectors in the contraction occupy positions zero
and two. This accounts for the minus sign in the double chart. -/

open Matrix
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n : ℕ} {R : Type*} [CommRing R]

theorem sparse (M : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (j : Fin (n+1)) (h : ∀ i, i ≠ j → M 0 i = 0) :
    M.det = (-1)^j.val * M 0 j * (M.submatrix Fin.succ j.succAbove).det := by
  rw [det_succ_row_zero,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  intro i _ hi
  rw [h i hi,mul_zero,zero_mul]

def stripe (a b : R) : Fin (n+3) → R :=
  Fin.cons a (Fin.cons 0 (Fin.cons b 0))

def inset (x : Fin (n+1) → R) : Fin (n+3) → R :=
  Fin.cons 0 (Fin.cons (x 0) (Fin.cons 0 (x ∘ Fin.succ)))

def blocked (a b c d : R) (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    Matrix (Fin (n+3)) (Fin (n+3)) R :=
  Matrix.of (Fin.cons (stripe a b) (Fin.cons (stripe c d) (fun i => inset (M i))))

theorem blocked_det (a b c d : R) (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (blocked a b c d M).det = (b*c-a*d)*M.det := by
  let H := blocked a b c d M
  let j : Fin (n+3) := (0 : Fin (n+1)).succ.succ
  let U := H.submatrix Fin.succ Fin.succ
  let V := H.submatrix Fin.succ j.succAbove
  have hu : ∀ i, i ≠ (1 : Fin (n+2)) → U 0 i = 0 := by
    intro i hi
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases
      · exact False.elim (hi rfl)
      · rfl
  have hv : ∀ i, i ≠ 0 → V 0 i = 0 := by
    intro i hi
    cases i using Fin.cases with
    | zero => contradiction
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [V,H,blocked,stripe,submatrix_apply,of_apply,Fin.cons_succ,
          Fin.cons_zero,j,Fin.succ_succAbove_succ,Fin.succAbove_zero,Function.comp_apply]
        rfl
  have u : U.submatrix Fin.succ (1 : Fin (n+2)).succAbove = M := by
    ext i l
    cases l using Fin.cases with
    | zero => rfl
    | succ l => simp [U,H,blocked,inset,Fin.one_succAbove_succ]
  have v : V.submatrix Fin.succ (0 : Fin (n+2)).succAbove = M := by
    ext i l
    cases l using Fin.cases with
    | zero => rfl
    | succ l => simp only [V,H,blocked,inset,j,submatrix_apply,of_apply,Fin.cons_succ,
        Fin.succ_succAbove_succ,Fin.succAbove_zero,Function.comp_apply]
  have hu' : U.det = -d*M.det := by
    rw [sparse _ _ hu,u,Fin.val_one,pow_one,neg_one_mul]
    rfl
  have hv' : V.det = c*M.det := by
    rw [sparse _ _ hv,v,Fin.val_zero,pow_zero,one_mul]
    rfl
  rw [det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  have h0 : ∀ i : Fin n, H 0 i.succ.succ.succ = 0 := fun _ => rfl
  change (-1: R)^0 * a * U.det + ((-1)^1 * 0 * _ + ((-1)^2 * b * V.det +
    ∑ i : Fin n, (-1)^i.succ.succ.succ.val * H 0 i.succ.succ.succ *
      (H.submatrix Fin.succ i.succ.succ.succ.succAbove).det)) = _
  simp only [h0,hu',hv',mul_zero,zero_mul,Finset.sum_const_zero]
  ring

end FQHEResearch.OrbitalWindow.Mark
