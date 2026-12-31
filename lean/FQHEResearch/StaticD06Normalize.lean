import FQHEResearch.StaticD06Spectator
import FQHEResearch.StaticD06GramJoint

/-! The full spin cost contains the reduced metric and a nonnegative
spectator excitation. The minimizing inclusion kills this excitation
on both sides of the matching. -/

namespace FQHEResearch.StaticD06
noncomputable section

def flat (p j k : ℕ) (z : Cell) :=
  side p j k (reduced z) + spectatorError p j k z / oscillatorWeight 1 j

def encode (x : C9) : Cell := insertSpin (fun a => insertSpin (x a))

theorem encode_reduced (x : C9) : reduced (encode x) = x := by
  funext a
  simp only [reduced,encode,compress_insert]

theorem encode_center (x : C9) :
    reverseCell (encode x) (false,true) + reverseCell (encode x) (true,false) = 0 := by
  funext b
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> simp [reverseCell,encode,insertSpin]

theorem reverse_encode (x : C9) :
    reverseCell (encode x) = encode (transpose x) := by
  funext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [reverseCell,encode,insertSpin,transpose]

theorem flat_encode (p j k : ℕ) (x : C9) :
    flat p j k (encode x) = side p j k x := by
  simp [flat,encode_reduced,spectatorError,encode_center,spinEnergy_zero]

theorem side_le_flat (p j k : ℕ) (z : Cell) :
    side p j k (reduced z) ≤ flat p j k z := by
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (by positivity) (spinEnergy_nonneg _ _ _)) (Nat.cast_nonneg _))

theorem cell_scale (p M q r : ℕ) (a : ℂ) (z : Cell) :
    cellCost p M q r (a • z) = ‖a‖^2 * cellCost p M q r z := by
  unfold cellCost
  rw [mul_left_comm (‖a‖^2)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change spectator r c * spinEnergy p q (a • fun b => z b c) = _
  rw [spinEnergy_scale,mul_left_comm]

theorem cell_flat {p j : ℕ} (hj : j%2 = (p-1)%2) (M k : ℕ) (z : Cell) :
    cellCost p M (j+2) (k+2) z = (ketWeight (M-(j+k)) j k : ℝ) * flat p j k z := by
  have hr (i : I) : compress (compress (reverseCell z) i) = fun a => reduced z a i :=
    funext fun a => reduced_reverse z a i
  have hs : (∑ i, G k i * spinEnergy p (j+2) (compress (reverseCell z) i)) =
      (oscillatorWeight 1 j : ℝ) * side p j k (reduced z) := by
    rw [side,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [spin_complex hj,hr,mul_left_comm]
  rw [cellCost,spectator_sum,hs,show M+4-(j+2)-(k+2) = M-(j+k) by omega,flat,
    ketWeight,show oscillatorWeight 2 k = oscillatorWeight 1 k from rfl,Nat.cast_mul,Nat.cast_mul]
  have hn : (oscillatorWeight 1 j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (oscillatorWeight_pos _ _).ne'
  field_simp
  ring

theorem cell_normal {p j : ℕ} (hj : j%2 = (p-1)%2) (M k : ℕ) (t : I) (z : Cell) :
    cellCost p M (j+2) (k+2) z = flat p j k ((root M (t,j,k) : ℂ) • z) := by
  have he := cell_scale p M (j+2) (k+2) (root M (t,j,k)) z
  rw [cell_flat hj,Complex.norm_real,Real.norm_eq_abs,sq_abs,root,Real.sq_sqrt (by positivity)] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (ketWeight_pos _ _ _).ne' :
    (ketWeight (M-(j+k)) j k : ℝ) ≠ 0) he.symm

end
end FQHEResearch.StaticD06
