import FQHEResearch.ChargedF05DeletedSeedEval
import FQHEResearch.ChargedF05Vanish
import Mathlib.Algebra.MvPolynomial.Funext

/-! Exact physical polynomial specialization of the deleted seed.
Three distinct symbolic leading positions represent x,u,v; the
original two coincident pairs duplicate u,v, not x. -/
open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA02PhysicalDelta OrderJump JainA05RowPermutation

variable {n : ℕ}

theorem eval_pin_cons (w : ℂ) (y : Fin n → ℂ) (F : V (n+1)) :
    eval y (pin n w F) = eval (Fin.cons w y) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [pin,chargedResidueHeadSpecialize_C]
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,hF,map_mul,eval_X]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [pin,chargedResidueHeadSpecialize_X_zero]
    · simp [pin,chargedResidueHeadSpecialize_X_succ]

theorem eval_pair_cons (w : ℂ) (y : Fin n → ℂ) (F : V (n+2)) :
    eval y (chargedPairSpecialize n w F) =
      eval (Fin.cons w (Fin.cons w y)) F := by
  simpa only [Fin.cons_zero,Fin.cons_succ] using
    eval_pair (Fin.cons w (Fin.cons w y)) (by simp) F

theorem deletedPairValues (x u v : ℂ) (y : Fin (n+1) → ℂ) :
    (Fin.cons x (Fin.cons u (Fin.cons u (Fin.cons v (Fin.cons v y))))) =
      ((Fin.cons x (Fin.cons u (Fin.cons v y))) : Fin (n+4) → ℂ) ∘ deletedPairCollapse n := by
  funext i
  refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => Fin.cases ?_
    (fun c => Fin.cases ?_ (fun d => Fin.cases ?_ (fun t => ?_) d) c) b) a) i
  · have h : deletedPairCollapse n 0 = 0 := by apply Fin.ext; simp [deletedPairCollapse]
    simp [h,Function.comp_apply]
  · have h : deletedPairCollapse n (0 : Fin (n+5)).succ = 1 := by
      apply Fin.ext
      simp [deletedPairCollapse]
    rw [Function.comp_apply,h]
    change _ = ((Fin.cons x (Fin.cons u (Fin.cons v y))) : Fin (n+4) → ℂ) (0 : Fin (n+3)).succ
    simp only [Fin.cons_succ,Fin.cons_zero]
  · have h : deletedPairCollapse n (0 : Fin (n+4)).succ.succ = 1 := by
      apply Fin.ext
      simp [deletedPairCollapse]
    rw [Function.comp_apply,h]
    change _ = ((Fin.cons x (Fin.cons u (Fin.cons v y))) : Fin (n+4) → ℂ) (0 : Fin (n+3)).succ
    simp only [Fin.cons_succ,Fin.cons_zero]
  · have h : deletedPairCollapse n (0 : Fin (n+3)).succ.succ.succ = 2 := by
      apply Fin.ext
      simp [deletedPairCollapse]
    rw [Function.comp_apply,h]
    change _ = ((Fin.cons x (Fin.cons u (Fin.cons v y))) : Fin (n+4) → ℂ) (0 : Fin (n+2)).succ.succ
    simp only [Fin.cons_succ,Fin.cons_zero]
  · have h : deletedPairCollapse n (0 : Fin (n+2)).succ.succ.succ.succ = 2 := by
      apply Fin.ext
      simp [deletedPairCollapse]
    rw [Function.comp_apply,h]
    change _ = ((Fin.cons x (Fin.cons u (Fin.cons v y))) : Fin (n+4) → ℂ) (0 : Fin (n+2)).succ.succ
    simp only [Fin.cons_succ,Fin.cons_zero]
  · have h : deletedPairCollapse n t.succ.succ.succ.succ.succ =
        t.succ.succ.succ := by
      apply Fin.ext
      change (if t.val+1+1+1+1+1=0 then 0 else if t.val+1+1+1+1+1≤2 then 1 else if t.val+1+1+1+1+1≤4 then 2 else t.val+1+1+1+1+1-2) = t.val+1+1+1
      have h5 : 4 < t.val+1+1+1+1+1 := by omega
      rw [if_neg (show ¬t.val+1+1+1+1+1=0 by omega),
        if_neg (show ¬t.val+1+1+1+1+1≤2 by omega),
        if_neg (show ¬t.val+1+1+1+1+1≤4 by omega)]
      omega
    simp only [Function.comp_apply,Fin.cons_succ,h]

def deletedRead (n : ℕ) (x u v : ℂ) (F : V (n+6)) : V (n+1) :=
  chargedPairSpecialize (n+1) v (chargedPairSpecialize (n+3) u (pin (n+5) x F))

def distinctRead (n : ℕ) (x u v : ℂ) (F : V (n+4)) : V (n+1) :=
  pin (n+1) v (pin (n+2) u (pin (n+3) x F))

theorem deleted_symSeed_read (n : ℕ) (x u v : ℂ) :
    deletedRead n x u v (symSeed (n+3)) =
      C (deletedMultiplicity n : ℂ) * (distinctRead n x u v (Delta (n+3)))^2 *
        C ((v-u)^(2*(n+3))) := by
  apply MvPolynomial.funext
  intro y
  simp only [deletedRead,distinctRead,eval_pin_cons,eval_pair_cons,map_mul,map_pow,eval_C]
  rw [deletedPairValues,deleted_symSeed_eval]
  have h1 : ((Fin.cons x (Fin.cons u (Fin.cons v y))) : Fin (n+4) → ℂ) (1 : Fin (n+4)) = u := by
    change ((Fin.cons x (Fin.cons u (Fin.cons v y))) : Fin (n+4) → ℂ) (0 : Fin (n+3)).succ = u
    simp only [Fin.cons_succ,Fin.cons_zero]
  have h2 : ((Fin.cons x (Fin.cons u (Fin.cons v y))) : Fin (n+4) → ℂ) (2 : Fin (n+4)) = v := by
    change ((Fin.cons x (Fin.cons u (Fin.cons v y))) : Fin (n+4) → ℂ) (0 : Fin (n+2)).succ.succ = v
    simp only [Fin.cons_succ,Fin.cons_zero]
  rw [h1,h2]
  ring

end FQHEResearch.OrbitalWindow.Mark
