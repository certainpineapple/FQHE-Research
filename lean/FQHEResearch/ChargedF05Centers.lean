import FQHEResearch.ChargedF05Pole

/-! W.H. Bookkeeping for a list of distinct centers and their marker
counts. Inserting a marker adds one logarithmic derivative to N. -/

open Polynomial Finset
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
open JainA05LocalRows

structure Chart (k j : ℕ) where
  w : Fin k → ℂ
  distinct : Function.Injective w
  seen : Fin k → ℕ
  count : ∑ i, seen i = j

variable {k j p : ℕ} (q : Chart k j)

def push (i : Fin k) : Chart k (j+1) where
  w := q.w
  distinct := q.distinct
  seen l := q.seen l + if i = l then 1 else 0
  count := by simp [sum_add_distrib,q.count]

def marked (a : ℕ) : ℂ := ∑ i, q.seen i * (q.w i)^a

theorem marked_push (i : Fin k) (a : ℕ) :
    marked (push q i) a = marked q a + (q.w i)^a := by
  simp [marked,push,add_mul,sum_add_distrib]

def W : Uni := ∏ i, (X-C (q.w i))

def omitRoot (i : Fin k) : Uni := ∏ l ∈ univ.erase i, (X-C (q.w l))

def rate (p r : ℕ) := beta p + r * ((p:ℂ)-c p)

def N (p : ℕ) : Uni := ∑ i, C (rate p (q.seen i)) * omitRoot q i

theorem W_factor (i : Fin k) : W q = (X-C (q.w i))*omitRoot q i :=
  (mul_prod_erase _ (fun l => X-C (q.w l)) (mem_univ i)).symm

theorem N_push (i : Fin k) (p : ℕ) :
    N (push q i) p = N q p + C ((p:ℂ)-c p)*omitRoot q i := by
  have h (l : Fin k) : C (rate p ((push q i).seen l))*omitRoot (push q i) l =
      C (rate p (q.seen l))*omitRoot q l +
        (if i = l then C ((p:ℂ)-c p)*omitRoot q i else 0) := by
    by_cases he : i = l
    · subst l
      simp [rate,push,omitRoot,add_mul,mul_add,add_assoc]
    · simp [push,he,omitRoot]
  unfold N
  simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,if_true]

def slope (i : Fin k) : ℂ := ∏ l ∈ univ.erase i, (q.w i-q.w l)

theorem slope_ne (i : Fin k) : slope q i ≠ 0 :=
  prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr (q.distinct.ne (mem_erase.mp hl).1.symm)

theorem N_eval (p : ℕ) (i : Fin k) :
    (N q p).eval (q.w i) = rate p (q.seen i) * slope q i := by
  rw [N,eval_finset_sum,sum_eq_single i]
  · simp [omitRoot,slope,eval_prod]
  · intro l _ hl
    rw [eval_mul,omitRoot,eval_prod]
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨hl.symm,mem_univ i⟩) (by simp))
  · simp

theorem rate_ne (hp : 1 ≤ p) (r : ℕ) : rate p r ≠ 0 := by
  have h : 0 < (2*(p:ℝ)-(p-1)/2) + r*((p:ℝ)-(p-1)/2) := by
    have h₀ : (1:ℝ) ≤ p := by exact_mod_cast hp
    have hr := Nat.cast_nonneg (α:=ℝ) r
    nlinarith
  simpa [rate,beta,c] using Complex.ofReal_ne_zero.mpr h.ne'

end FQHEResearch.OrbitalWindow.Mark
