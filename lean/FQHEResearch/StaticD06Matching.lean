import FQHEResearch.StaticD06FullGrid

/-! The six oriented contacts and their opposite spectators. The edge
orientation fixes the sign of the one-excitation column. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four

abbrev Edge := Fin 6
abbrev Spin := Bool × Bool

def left (t : I) : Edge := ⟨t.val,by omega⟩
def right (t : I) : Edge := ⟨5-t.val,by omega⟩
def matchingCut (t : I) : Fin 7 := ⟨4+t.val,by omega⟩
def opposite (e : Edge) : Edge := ⟨5-e.val,by omega⟩
def chart (e : Edge) : I := ⟨min e.val (5-e.val),by omega⟩

theorem matching_ends : ∀ t : I,
    ends (left t) = (canonical t 0,canonical t 1) ∧
    ends (right t) = (canonical t 2,canonical t 3) := by decide

theorem matching_incident : ∀ t e, Inside (matchingCut t) e ↔ e = left t ∨ e = right t :=
  by decide

theorem chart_left (t : I) : chart (left t) = t := by ext; simp [chart,left]; omega
theorem chart_right (t : I) : chart (right t) = t := by ext; simp [chart,right]; omega

theorem opposite_left (t : I) : opposite (left t) = right t := rfl
theorem opposite_right (t : I) : opposite (right t) = left t := by ext; simp [opposite,right,left]; omega

theorem all_edges (e : Edge) : e = left (chart e) ∨ e = right (chart e) :=
  (by decide : ∀ e, e = left (chart e) ∨ e = right (chart e)) e

def spin (e : Edge) (s : Pattern 4) : Spin := (s (ends e).1,s (ends e).2)

def arity (b : Spin) : ℕ := flag b.1 + flag b.2

def pattern (e : Edge) (b c : Spin) : Pattern 4 :=
  setPair (ends e).1 (ends e).2
    (setPair (ends (opposite e)).1 (ends (opposite e)).2 (fun _ => false) c.1 c.2) b.1 b.2

@[simp] theorem spin_pattern : ∀ e b c, spin e (pattern e b c) = b := by decide +kernel
@[simp] theorem other_pattern : ∀ e b c, spin (opposite e) (pattern e b c) = c := by decide +kernel

theorem pattern_reverse (e : Edge) (b c : Spin) : pattern (opposite e) c b = pattern e b c := by
  funext i
  exact (by decide +kernel : ∀ e b c i, pattern (opposite e) c b i = pattern e b c i) e b c i

theorem total_bars (e : Edge) (s : Pattern 4) :
    bars s = arity (spin e s) + arity (spin (opposite e) s) := by
  have h : ∀ a b c d : Bool, ∀ e : Edge, bars ![a,b,c,d] =
      arity (spin e ![a,b,c,d]) + arity (spin (opposite e) ![a,b,c,d]) := by
    simp only [bars,Fin.sum_univ_succ]
    decide +kernel
  have he : ![s 0,s 1,s 2,s 3] = s := by funext i; fin_cases i <;> rfl
  simpa only [he] using h (s 0) (s 1) (s 2) (s 3) e

@[simp] theorem pattern_bars (e : Edge) (b c : Spin) :
    bars (pattern e b c) = arity b + arity c := by
  rw [total_bars e,spin_pattern,other_pattern]

@[simp] theorem pattern_low : ∀ e, pattern e (false,false) (false,false) = fun _ => false := by
  intro e
  funext i
  exact (by decide : ∀ e i, pattern e (false,false) (false,false) i = false) e i

end FQHEResearch.StaticD06
