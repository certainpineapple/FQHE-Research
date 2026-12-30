import FQHEResearch.LaughlinE05Lagrange
import FQHEResearch.LaughlinE05Delete

/-! Cofactor expansion for wedging one orbital against a forbidden row. -/

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset
open FQHEResearch.LaughlinE04 (P delta)
noncomputable section

def wedgeRow (a r k p : ℕ) : P (a+1) :=
  ∑ i : Fin (a+1), cofactor i * X i ^ p * rename i.succAbove (symG a r k).val

def transfer (a r k p : ℕ) :=
  exterior (symG (a+1) 1) (symG (a+1) r) r (a+1) k p

theorem wedge_laplace (a r k p : ℕ) :
    wedgeRow a r k p = ∑ d ∈ range (r+1), if d ≤ k then laplace a (p+d) *
      ((-1)^d * (r.choose d : P (a+1))) * (symG (a+1) r (k-d)).val else 0 := by
  simp only [wedgeRow,delete_formula,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases h : d ≤ k
  · simp only [if_pos h,laplace,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [pow_add]
    ring
  · simp [h]

theorem transfer_identity (a r k p : ℕ) :
    wedgeRow a r k p = delta (a+1) * (transfer a r k p).val := by
  change _ = delta (a+1) * incl (a+1) (transfer a r k p)
  rw [wedge_laplace,transfer,exterior,map_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [laplace_value]
  by_cases hd : d ≤ k
  · by_cases ha : a ≤ p+d
    · rw [if_pos hd,if_pos ha,if_pos ⟨hd,by omega⟩,
        show p+d+1-(a+1) = p+d-a by omega,map_mul,map_mul,map_mul,
        map_pow,map_neg,map_one,map_natCast]
      change _ = delta (a+1) * ((-1)^d * (r.choose d : P (a+1)) *
        (symG (a+1) 1 (p+d-a)).val * (symG (a+1) r (k-d)).val)
      ring
    · rw [if_pos hd,if_neg ha,if_neg (by omega),map_zero]
      simp
  · rw [if_neg hd,if_neg (by omega),map_zero,mul_zero]

end
end FQHEResearch.LaughlinE05
