import FQHEResearch.ChargedB09Rows
import FQHEResearch.ChargedB08Span
import Mathlib.Tactic.FieldSimp

/-! Integer diagonals of one-particle projections at input degree 14,
effective flux 3 and physical flux 17. -/

namespace FQHEResearch.ChargedB09
open JainProjectionWeights

abbrev Operator := Promotion.Row 14 3

structure Diagonal where
  shift : ℤ
  values : ℕ → ℤ

def orbital (l i : ℕ) : Diagonal :=
  ⟨(i:ℤ)-l, coeff l i⟩

def spinor (d b v : ℕ) : Diagonal :=
  ⟨(v:ℤ)-b, fun t =>
    (fall (17-(t+v-b)+(d-b)) (d-b) * fall (t+v) b : ℕ)⟩

def unit (s j : ℕ) : Diagonal :=
  ⟨(j:ℤ)-s, fun t => if s = t then 1 else 0⟩

noncomputable def Diagonal.op (a : Diagonal) : Operator :=
  fun t j => if (j.val:ℤ) = t.val+a.shift then (a.values t.val : ℂ) else 0

theorem unit_eq (s : Fin 15) (j : Fin 18) :
    (unit s j).op = Promotion.unitRow (P:=14) (m:=3) s j := by
  funext t r
  simp only [Diagonal.op, unit, Promotion.unitRow]
  by_cases ht : t = s
  · subst t
    by_cases hr : r = j
    · subst r
      have hd : (j.val : ℤ) = (s.val : ℤ) + ((j.val : ℤ) - (s.val : ℤ)) := by omega
      simp only [if_pos hd, if_pos (show s.val = s.val from rfl),
        if_pos (show s = s ∧ j = j from ⟨rfl,rfl⟩), Int.cast_one, if_true, true_and]
    · have hd : (r.val : ℤ) ≠ (s.val : ℤ) + ((j.val : ℤ) - (s.val : ℤ)) := by
        intro he
        apply hr
        apply Fin.ext
        omega
      rw [if_neg hd, if_neg (show ¬ (s = s ∧ r = j) from fun h => hr h.2)]
  · have hs : s.val ≠ t.val := by
      intro he
      exact ht (Fin.ext he.symm)
    rw [if_neg (show ¬ (t = s ∧ r = j) from fun h => ht h.1)]
    by_cases hd : (r.val : ℤ) = (t.val : ℤ) + ((j.val : ℤ) - (s.val : ℤ))
    · simp only [if_pos hd, if_neg hs, Int.cast_zero]
    · rw [if_neg hd]

private theorem fall_mul (a b : ℕ) :
    fall (a+b) b * a.factorial = (a+b).factorial := by
  induction b generalizing a with
  | zero => simp [fall]
  | succ b ih =>
    have h (k : ℕ) : fall (a+b+1) (k+1) = (a+b+1) * fall (a+b) k := by
      induction k with
      | zero => simp [fall]
      | succ k ih' =>
        rw [fall,Nat.add_sub_add_right,ih',show fall (a+b) (k+1) = (a+b-k)*fall (a+b) k by rfl]; ac_rfl
    rw [← Nat.add_assoc,h,mul_assoc,ih,Nat.factorial_succ]

noncomputable def normalization (d : ℕ) : ℂ :=
  ((18+d).factorial : ℂ) / (18:ℕ).factorial

theorem normalization_ne (d : ℕ) : normalization d ≠ 0 :=
  div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (by exact_mod_cast Nat.factorial_ne_zero _)

private theorem norm_ratio (a b x y : ℕ) (h : a+b = 17) :
    normalization (x+y) * ((sphereNorm (a+x) (b+y):ℂ) / sphereNorm a b) =
      ((fall (a+x) x * fall (b+y) y : ℕ) : ℂ) := by
  have hx : a+x+(b+y)+1 = 18+(x+y) := by omega
  have hy : a+b+1 = 18 := by omega
  unfold normalization sphereNorm
  rw [hx,hy,← fall_mul a x,← fall_mul b y]
  push_cast
  have ha : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hb : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hc : ((18+x+y).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hd : ((18:ℕ).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [← Nat.add_assoc 18 x y]
  field_simp <;> ring

theorem spinor_eq (w : Promotion.Mode 3) :
    (spinor w.depth w.b w.v).op = normalization w.depth • w.row 14 := by
  funext t j
  simp only [Diagonal.op,spinor,Pi.smul_apply,smul_eq_mul]
  split
  · next he =>
    have hw := w.balance
    rw [w.diag t j (by omega),show w.u+(14-t.val) = 17-j.val+w.a by omega,
      show w.v+t.val = j.val+w.b by omega,show t.val+w.v-w.b = j.val by omega,
      show t.val+w.v = j.val+w.b by omega,show w.depth-w.b = w.a by
        simp [Promotion.Mode.depth]]
    exact (norm_ratio _ _ w.a w.b (by omega)).symm
  · next he => rw [w.off t j (by omega),mul_zero]

end FQHEResearch.ChargedB09
