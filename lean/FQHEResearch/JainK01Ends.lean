import FQHEResearch.JainK01Mirror

/-! Appendix A2. The six lowest-displacement rows and their reflected
partners give the endpoint pieces required by the concatenation. -/

namespace FQHEResearch.JainK01Ends
open FQHEResearch
open JainK01Rows JainK01Exact JainK01Numbers JainK01Witness JainK01Edge
open JainK01Mirror JainK01Saturation JainK01Chain

def low : Fin 6 → Label := label ∘ select sixRows 6

theorem low_bounds (i : Fin 6) :
    (low i).1 < 3 ∧ -2 ≤ disp (low i) ∧ disp (low i) ≤ 0 := by
  fin_cases i <;> decide

theorem exponent_bound (i : Fin 6) : select firstSix 6 i ≤ 10 := by
  fin_cases i <;> decide

variable {n M u : ℕ}

theorem first (hn : 4 ≤ n) (M : ℕ) : Piece n M 0 6 (-2) 0 := by
  refine ⟨low,select firstSix 6,fun i => lt_trans (low_bounds i).1 (by omega),
    fun i => (low_bounds i).2,?_⟩
  have hs : (steps 0 : Fin 6 → ℕ) = Fin.val := by funext i; simp [steps]
  rw [hs]
  exact edge_ne M

theorem last (hn : 4 ≤ n) (hM : M = 7*n-5) (hu : u = 3*n-6) :
    Piece n M u 6 ((n : ℤ)-3) ((n : ℤ)-1) := by
  refine ⟨mirror n ∘ low,fun i => M-select firstSix 6 i,?_,?_,?_⟩
  · intro i
    simp only [Function.comp_apply,mirror]
    omega
  · intro i
    have h := low_bounds i
    simp only [Function.comp_apply,mirror,disp] at *
    omega
  rw [triple_mirror hn hM hu low (fun i => lt_trans (low_bounds i).1 (by omega)) _
    (fun i => le_trans (exponent_bound i) (by omega))]
  exact edge_ne M

end FQHEResearch.JainK01Ends
