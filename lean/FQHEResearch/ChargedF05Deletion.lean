import FQHEResearch.ChargedF05Support
import FQHEResearch.ChargedF05Descent

/-! W.3. Removing a window orbital amounts to reading an ordinary
one-variable coefficient before imposing the window on the remaining
particles. The case of a single incoming particle ends in the vacuum. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow
open JainA05RankStability.Exterior JainA02RelativeIdeal JainA05LocalRows
open JainA05Detector

variable {n p ℓ : ℕ}

def headSplit (n : ℕ) : Split (n+1) 0 n where
  toFun := Fin.cases (.inl 0) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv i := by
    cases i with
    | inl i => rw [show i = 0 by omega]; simp
    | inr i => simp

def firstCoeff (d : ℕ) : P (n+1) →ₗ[ℂ] P n :=
  coefficient (headSplit n) (Finsupp.equivFunOnFinite.symm (fun _ => d))

def tailExp (a : Exp (n+1)) : Exp n := restrictExp (inIdx (headSplit n)) a

theorem first_coeff (a : Exp (n+1)) (f : P (n+1)) :
    coeff a f = coeff (tailExp a) (firstCoeff (a 0) f) := by
  have he : restrictExp (outIdx (headSplit n)) a =
      Finsupp.equivFunOnFinite.symm (fun _ => a 0 : Fin 1 → ℕ) := by
    ext i; rfl
  rw [coeff_separate (headSplit n),he]
  rfl

theorem tail_degree (a : Exp (n+1)) : a.degree = a 0 + (tailExp a).degree := by
  rw [degree_eq_sum,degree_eq_sum,Fin.sum_univ_succ]
  rfl

theorem cut_window (i : Fin ℓ) (f : P (n+1)) :
    cut i (window ℓ f) = window ℓ (firstCoeff i.val f) := by
  funext x
  let a := labels (Fin.cons i x : Fin (n+2) → Fin ℓ)
  have hz : a 0 = i.val := by simp [a,labels]
  have ht : tailExp a = labels x := by
    ext j
    change a j.succ = (x j).val
    simp [a,labels]
  change coeff a f = coeff (labels x) _
  rw [first_coeff,hz,ht]

theorem firstCoeff_mem (hp : 1 ≤ p) {f : P (n+1)} (hf : f ∈ U (n+1) p)
    (d : ℕ) : firstCoeff d f ∈ U n p :=
  coefficient_U (headSplit n) _ hp hf

theorem disk_stable (hp : 1 ≤ p) : Stable (disk p ℓ) := by
  intro m _ f hf i
  cases m with
  | zero => exact Submodule.mem_top
  | succ n =>
    obtain ⟨g,hg,rfl⟩ := hf
    rw [cut_window]
    exact ⟨_,firstCoeff_mem hp hg _,rfl⟩

end FQHEResearch.OrbitalWindow
