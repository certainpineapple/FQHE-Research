import FQHEResearch.StaticD06Powers

/-! Monomial basis in a matching frame, with all three occupation
numbers and the unnormalized Fischer weights. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05.Four MvPolynomial
noncomputable section

def coord (t l : I) : P 4 := create (axisAt t l)

def ket (t : I) (n j k : ℕ) : P 4 :=
  coord t 0 ^ n * (coord t 1 ^ j * (coord t 2 ^ k * 1))

def ketWeight (n j k : ℕ) :=
  oscillatorWeight 0 n * oscillatorWeight 1 j * oscillatorWeight 2 k

theorem oscillatorWeight_pos (l : I) (n : ℕ) : 0 < oscillatorWeight l n :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos (by unfold lengthSq; split <;> decide) _)

theorem ketWeight_pos (n j k : ℕ) : 0 < ketWeight n j k :=
  Nat.mul_pos (Nat.mul_pos (oscillatorWeight_pos _ _) (oscillatorWeight_pos _ _))
    (oscillatorWeight_pos _ _)

theorem lower_one (v : Axis) : lower v 1 = 0 := by simp [lower]

theorem lower_tail (t l m : I) (h : l ≠ m) (a : ℕ) (f : P 4)
    (hf : lower (axisAt t l) f = 0) :
    lower (axisAt t l) (coord t m ^ a * f) = 0 := by
  rw [lower_mul,lower_power,coord,lower_axis,if_neg h,hf]
  ring

theorem lower_pair (t : I) (j k : ℕ) :
    lower (axisAt t 0) (coord t 1 ^ j * (coord t 2 ^ k * 1)) = 0 :=
  lower_tail _ _ _ (by decide) _ _ (lower_tail _ _ _ (by decide) _ _ (lower_one _))

theorem pairing_ket (t : I) (n j k m a b : ℕ) :
    pairing (k+j+n) (ket t n j k) (ket t m a b) =
      if n = m ∧ j = a ∧ k = b then (ketWeight n j k : ℂ) else 0 := by
  unfold ket
  erw [pairing_powers t 0 _ _ (k+j) n m (lower_pair t j k) (lower_pair t a b),
    pairing_powers t 1 _ _ k j a (lower_tail t 1 2 (by decide) k _ (lower_one _))
      (lower_tail t 1 2 (by decide) b _ (lower_one _))]
  have hk := pairing_powers t 2 1 1 0 k b (lower_one _) (lower_one _)
  rw [zero_add,pairing_unit] at hk
  erw [hk]
  simp only [ketWeight,Nat.cast_mul]
  split_ifs <;> first | omega | ring

theorem coord_expression (t l : I) :
    coord t l =
      let r := canonical t
      let d := fun i j => (X (r i) - X (r j) : P 4)
      ![d 0 2 + d 1 3,d 1 0,d 3 2] l := by
  have hr : labels (base t) = canonical t := by funext i; fin_cases i <;> rfl
  fin_cases l <;> simp [coord,create,axisAt,direction,hr,sub_mul,add_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,ite_mul] <;> ring

theorem coord_relative (t l : I) : StaticD05.Relative 4 1 (coord t l) := by
  have h (i j : Fin 4) : StaticD05.Relative 4 1 (X i - X j) := by
    simpa using StaticD05.relative_difference_pow j i 1
  rw [coord_expression]
  fin_cases l
  · exact (h _ _).add (h _ _)
  · exact h _ _
  · exact h _ _

theorem ket_relative (t : I) (n j k : ℕ) :
    StaticD05.Relative 4 (k+j+n) (ket t n j k) := by
  have h (l : I) (r : ℕ) : StaticD05.Relative 4 r (coord t l ^ r) := by
    induction r with
    | zero => simpa using StaticD05.Relative.const (n := 4) 1
    | succ r ih => rw [pow_succ]; exact ih.mul (coord_relative _ _)
  rw [ket,mul_one,show k+j+n = n+(j+k) by omega]
  exact (h _ _).mul ((h _ _).mul (h _ _))

end
end FQHEResearch.StaticD06
