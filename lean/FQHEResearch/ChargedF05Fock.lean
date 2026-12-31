import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-! Paper V, W.7–8. Labelled coordinates in the window. A coefficient of an
ordered Slater vector is extended with its sign to all particle labellings.
There is no factorial in a one-particle annihilation in these coordinates. -/

noncomputable section
namespace FQHEResearch.OrbitalWindow

abbrev State (ℓ m : ℕ) := (Fin m → Fin ℓ) → ℂ

variable {ℓ m : ℕ}

def cut (i : Fin ℓ) : State ℓ (m+1) →ₗ[ℂ] State ℓ m where
  toFun f x := f (Fin.cons i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cut_ext {f g : State ℓ (m+1)} (h : ∀ i, cut i f = cut i g) : f = g := by
  funext x
  have he : f (Fin.cons (x 0) (Fin.tail x)) = g (Fin.cons (x 0) (Fin.tail x)) :=
    congrFun (h (x 0)) (Fin.tail x)
  rwa [Fin.cons_self_tail] at he

def create (i : Fin ℓ) : State ℓ m →ₗ[ℂ] State ℓ (m+1) where
  toFun f x := ∑ j : Fin (m+1), if x j = i then (-1 : ℂ)^j.val * f (x ∘ j.succAbove) else 0
  map_add' f g := by
    funext x
    simp only [Pi.add_apply,mul_add,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp [mul_left_comm]

theorem cut_create_vacuum (i j : Fin ℓ) (f : State ℓ 0) :
    cut j (create i f) = if j = i then f else 0 := by
  funext x
  have he : (Fin.cons j x ∘ (0 : Fin 1).succAbove) = x := Subsingleton.elim _ _
  simp [cut,create,he,ite_apply,Function.comp_def]

theorem cut_create (i j : Fin ℓ) (f : State ℓ (m+1)) :
    cut j (create i f) = (if j = i then f else 0) - create i (cut j f) := by
  funext x
  have he (k : Fin (m+1)) :
      Fin.cons j x ∘ k.succ.succAbove = Fin.cons j (x ∘ k.succAbove) := by
    funext a
    cases a using Fin.cases <;> simp [Fin.succ_succAbove_zero]
  have hz : Fin.cons j x ∘ (0 : Fin (m+2)).succAbove = x := by
    funext a
    simp
  change (∑ k : Fin (m+2), if (Fin.cons j x : Fin (m+2) → Fin ℓ) k = i then
    (-1 : ℂ)^k.val * f (Fin.cons j x ∘ k.succAbove) else 0) = _
  rw [Fin.sum_univ_succ]
  simp only [hz,he,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
    pow_succ,mul_neg_one,neg_mul,Pi.sub_apply,ite_apply,Pi.zero_apply,create,cut,
    LinearMap.coe_mk,AddHom.coe_mk,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by split <;> simp

/-- Antisymmetry checked one adjacent exchange at a time. -/
def Skew : (m : ℕ) → State ℓ m → Prop
  | 0, _ => True
  | 1, _ => True
  | m+2, f => (∀ i, Skew (m+1) (cut i f)) ∧ ∀ i j, cut j (cut i f) = -cut i (cut j f)

theorem Skew.cut_mem {f : State ℓ (m+1)} (h : Skew _ f) (i : Fin ℓ) : Skew _ (cut i f) := by
  cases m with
  | zero => trivial
  | succ m => exact h.1 i

end FQHEResearch.OrbitalWindow
