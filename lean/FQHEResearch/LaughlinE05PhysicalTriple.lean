import FQHEResearch.LaughlinE05Sorted

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 MvPolynomial Finset
noncomputable section

def reverseTuple (f : Fin a → Fin (L+1)) : Fin a → Fin (L+1) := fun i => (f i).rev

@[simp] theorem reverseTuple_twice (f : Fin a → Fin (L+1)) :
    reverseTuple (reverseTuple f) = f := by
  funext i
  exact Fin.rev_rev _

def reverseEquiv (a L : ℕ) : (Fin a → Fin (L+1)) ≃ (Fin a → Fin (L+1)) :=
  ⟨reverseTuple,reverseTuple,reverseTuple_twice,reverseTuple_twice⟩

theorem reverse_val (f : Fin a → Fin (L+1)) (i : Fin a) :
    tupleExp (reverseTuple f) i = L - tupleExp f i := by
  change L+1 - ((f i).val+1) = L-(f i).val
  omega

theorem reverse_test (f : Fin a → Fin (L+1)) :
    monomial (tupleExp (reverseTuple f)) (1:ℝ) = orbitalTest L (tupleExp f) := by
  unfold orbitalTest
  apply congrArg (fun d : Expo a => monomial d (1:ℝ))
  ext i
  rw [reverse_val]
  rfl

theorem reverse_vand (f : Fin 3 → Fin (L+1)) :
    vandThree (tupleExp (reverseTuple f)) = - vandThree (tupleExp f) := by
  have h (i : Fin 3) : ((tupleExp (reverseTuple f) i : ℕ):ℝ) = L - (tupleExp f i : ℕ) := by
    rw [reverse_val, Nat.cast_sub (tupleExp_fits f i)]
  unfold vandThree
  rw [h 0,h 1,h 2]
  ring

def labelledTriple (L K : ℕ) : Module.Dual ℝ (State 3 L) :=
  (1/6:ℝ) • ∑ f : Fin 3 → Fin (L+1), if (∑ i, tupleExp f i) = K then
    vandThree (tupleExp f) • test (orbitalTest L (tupleExp f)) else 0

theorem tripleOp_labelled (L K : ℕ) : tripleOp L K = labelledTriple L K := by
  classical
  unfold tripleOp labelledTriple
  rw [← Equiv.sum_comp (reverseEquiv 3 L)]
  rw [smul_sum,smul_sum]
  apply sum_congr rfl
  intro f _
  change (-1/6:ℝ) • (if (∑ i, tupleExp (reverseTuple f) i)+K=3*L then
    vandThree (tupleExp (reverseTuple f)) • test (monomial (tupleExp (reverseTuple f)) 1) else 0) = _
  have hsum : (∑ i, tupleExp (reverseTuple f) i) + (∑ i, tupleExp f i) = 3*L := by
    rw [← sum_add_distrib]
    have h (i : Fin 3) : tupleExp (reverseTuple f) i + tupleExp f i = L := by
      rw [reverse_val]
      exact Nat.sub_add_cancel (tupleExp_fits f i)
    simp only [h,sum_const,card_fin,nsmul_eq_mul]
    omega
  by_cases hk : (∑ i, tupleExp f i) = K
  · rw [if_pos (by omega),if_pos hk,reverse_vand,reverse_test]
    module
  · rw [if_neg (by omega),if_neg hk]
    simp

end
end FQHEResearch.LaughlinE05
