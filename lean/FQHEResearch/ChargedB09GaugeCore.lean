import FQHEResearch.ChargedB09Rows
import Mathlib.Data.Int.Basic

/-! Exact integer form of the two X.22 commutators. Check only the
unique admissible angular diagonal, rather than every output exponent.
Off-diagonal vanishing is a symbolic arithmetic consequence. -/
namespace FQHEResearch.ChargedB09

def rowEntryZ (l i t e : ℕ) : ℤ :=
  if t < 15 ∧ e < 18 ∧ e+l=t+i then coeff l i t else 0

def commUpZ (l i t e : ℕ) : ℤ :=
  (e+1 : ℕ) * rowEntryZ l i t (e+1) - (t : ℤ) * rowEntryZ l i (t-1) e

def commDownZ (l i t e : ℕ) : ℤ :=
  (18-e : ℕ) * (if e = 0 then 0 else rowEntryZ l i t (e-1)) -
    (14-t : ℕ) * rowEntryZ l i (t+1) e

def gaugeCheck (l : ℕ) : Bool :=
  (List.range (4+2*l)).all fun i => (List.range 15).all fun t =>
    let eu := t+i-(l+1)
    let ed := t+i+1-l
    (commUpZ l i t eu == (i : ℤ)*rowEntryZ l (i-1) t eu) &&
      (commDownZ l i t ed == (3+2*l-i : ℕ)*rowEntryZ l (i+1) t ed)

/-- Completeness of the unique angular-diagonal test for the up
commutator, including the boundary terms i=0 and t=0. -/
theorem commUp_of_check {l i t e : ℕ} (h : gaugeCheck l = true)
    (hi : i < 4+2*l) (ht : t < 15) :
    commUpZ l i t e = (i : ℤ)*rowEntryZ l (i-1) t e := by
  by_cases hg : e+l+1 = t+i
  · have he : e = t+i-(l+1) := by omega
    subst e
    have hc := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
      t (List.mem_range.mpr ht)
    exact eq_of_beq (Bool.and_eq_true_iff.mp hc).1
  · have ha : rowEntryZ l i t (e+1) = 0 := by
      unfold rowEntryZ
      rw [if_neg (by omega)]
    have hb : (t : ℤ)*rowEntryZ l i (t-1) e = 0 := by
      by_cases hz : t=0
      · simp [hz]
      · have he : rowEntryZ l i (t-1) e = 0 := by
          unfold rowEntryZ
          rw [if_neg (by omega)]
        rw [he,Int.mul_zero]
    have hc : (i : ℤ)*rowEntryZ l (i-1) t e = 0 := by
      by_cases hz : i=0
      · simp [hz]
      · have he : rowEntryZ l (i-1) t e = 0 := by
          unfold rowEntryZ
          rw [if_neg (by omega)]
        rw [he,Int.mul_zero]
    rw [commUpZ,ha,Int.mul_zero,hb,hc,Int.sub_zero]

/-- Down commutator including e=0 and the top i=3+2*l edge. -/
theorem commDown_of_check {l i t e : ℕ} (h : gaugeCheck l = true)
    (hi : i < 4+2*l) (ht : t < 15) :
    commDownZ l i t e = (3+2*l-i : ℕ)*rowEntryZ l (i+1) t e := by
  by_cases hg : e+l = t+i+1
  · have he : e = t+i+1-l := by omega
    subst e
    have hc := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
      t (List.mem_range.mpr ht)
    exact eq_of_beq (Bool.and_eq_true_iff.mp hc).2
  · have ha : (if e=0 then 0 else rowEntryZ l i t (e-1)) = 0 := by
      by_cases hz : e=0
      · simp [hz]
      · have he : rowEntryZ l i t (e-1) = 0 := by
          unfold rowEntryZ
          rw [if_neg (by omega)]
        simp only [if_neg hz,he]
    have hb : rowEntryZ l i (t+1) e = 0 := by
      unfold rowEntryZ
      rw [if_neg (by omega)]
    have hc : rowEntryZ l (i+1) t e = 0 := by
      unfold rowEntryZ
      rw [if_neg (by omega)]
    rw [commDownZ,ha,hb,hc,Int.mul_zero,Int.mul_zero,Int.mul_zero,Int.sub_zero]

end FQHEResearch.ChargedB09
