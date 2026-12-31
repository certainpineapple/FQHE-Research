import FQHEResearch.StaticD06Cells
import FQHEResearch.StaticD06SpinRows

/-! Completing the two one-excitation spin coordinates to relative and
center coordinates. Both are retained until the nonnegative center
contribution is discarded. -/

namespace FQHEResearch.StaticD06
noncomputable section

def reverseCell (z : Cell) : Cell := fun b c => z c b
def reduced (z : Cell) (i : I) : C3 := compress (compress z i)

def gramCost (p j k : ℕ) (z : I → C3) :=
  ∑ i, G k i * jetComplex p j (fun a => z a i)

def spectatorError (p j k : ℕ) (z : Cell) := (k+1:ℝ) *
  spinEnergy p (j+2) (reverseCell z (false,true) + reverseCell z (true,false))

theorem reduced_reverse (z : Cell) (a i : I) :
    reduced (reverseCell z) i a = reduced z a i := by
  fin_cases i <;> fin_cases a <;> simp [reduced,compress,reverseCell] <;> ring

theorem spinEnergy_neg (p q : ℕ) (x : Spinor) :
    spinEnergy p q (-x) = spinEnergy p q x := by
  simpa using spinEnergy_scale p q (-1) x

theorem spectator_weights (k : ℕ) (b : Spin) :
    spectator (k+2) b = (oscillatorWeight 1 k : ℝ) *
      (if b.1 then (if b.2 then 4*(k+1:ℝ)*(k+2) else 2*(k+1:ℝ))
       else (if b.2 then 2*(k+1:ℝ) else 1)) := by
  rcases b with ⟨a,b⟩
  have h₁ : k + 2 + 1 - 2 = k + 1 := by omega
  have h₂ : k + 2 + 2 - 2 = k + 2 := by omega
  cases a <;> cases b <;>
    simp [spectator,arity,flag,oscillatorWeight,lengthSq,h₁,h₂,Nat.factorial_succ] <;> ring

theorem spectator_sum (p j k : ℕ) (z : Cell) :
    (∑ c, spectator (k+2) c * spinEnergy p (j+2) (fun b => z b c)) =
      (oscillatorWeight 1 k : ℝ) *
        ((∑ i, G k i * spinEnergy p (j+2) (compress (reverseCell z) i)) +
          spectatorError p j k z) := by
  let x := reverseCell z
  let Q := spinEnergy p (j+2)
  change (∑ c, spectator (k+2) c * Q (x c)) = _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,spectator_weights,Fin.sum_univ_succ]
  change _ = (oscillatorWeight 1 k : ℝ) *
    ((G k 0 * Q (x (false,false)) + (G k 1 * Q (x (false,true)-x (true,false)) +
       (G k 2 * Q (-x (true,true)) + 0))) + (k+1:ℝ)*Q (x (false,true)+x (true,false)))
  have hv : G k 0 = 1 := by simp [G,metric]
  have ha : G k 1 = (k+1:ℝ) := by simp [G,metric]
  have hb : G k 2 = 4*(k+1:ℝ)*(k+2) := by simp [G,metric]
  have hp : Q (x (false,true)-x (true,false)) =
      2*Q (x (false,true)) + 2*Q (x (true,false)) - Q (x (false,true)+x (true,false)) :=
    eq_sub_of_add_eq' (spinEnergy_parallelogram p (j+2) _ _)
  rw [hv,ha,hb,hp,show Q (-x (true,true)) = Q (x (true,true)) from spinEnergy_neg _ _ _]
  simp only [if_true,Bool.false_eq_true,if_false]
  ring

end
end FQHEResearch.StaticD06
