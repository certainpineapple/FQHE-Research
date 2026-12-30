import FQHEResearch.StaticD03Binomial
import FQHEResearch.StaticD03ChartContact

/-! Reversing both slots of a contact flips a jet by the order parity.
This holds at finite flux as well as at the Gaussian limit. -/

namespace FQHEResearch.StaticD03.Chart
noncomputable section

theorem signs_flip (a b k : ℕ) : signs b a k = (-1)^k * signs a b k := by
  have h := signs_coeff b a k 1
  rw [one_pow, one_mul] at h
  rw [← h, ← signs_coeff]
  simp [sub_eq_add_neg, mul_comm]

theorem carrier_flip (a b k : ℕ) (t : ℝ) :
    carrier b a k t = (-1)^k * carrier a b k t := by
  unfold carrier
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : (-1 : ℝ)^(k-2*j) = (-1)^k := by
    have := Finset.mem_range.mp hj
    have h' : (k-2*j)+2*j = k := by omega
    simpa [pow_add, pow_mul] using congrArg (fun m => (-1 : ℝ)^m) h'
  rw [max_comm b a, signs_flip (max a b-b) (max a b-a), he]
  ring

def reverse (u : Product) : Product := ⟨u.right,u.left⟩

theorem jet_flip (u : Product) (k h r s : ℕ) (hr : r ≤ k) (hs : s ≤ h) (t : ℝ) :
    jet (reverse u) k h r s t = (-1)^(k+h) * jet u k h r s t := by
  simp only [jet, reverse]
  rw [carrier_flip u.left.z, signs_flip u.left.z, signs_flip (1-u.right.bar),
    signs_flip u.left.bar]
  have hp : (-1 : ℝ)^(k+h) =
      ((-1)^r * (-1)^(k-r)) * ((-1)^s * (-1)^(h-s)) := by
    rw [← pow_add, ← pow_add, ← pow_add, Nat.add_sub_of_le hr, Nat.add_sub_of_le hs]
  rw [hp]
  ring

theorem exponent_flip (u : Product) (k h r s : ℕ) :
    exponent (reverse u) k h r s = exponent u k h r s := by
  simp only [exponent, reverse, Nat.add_comm u.right.z u.left.z,
    Nat.add_comm u.right.bar u.left.bar]

theorem overlap_flip (u v : Product) (k h : ℕ) (t : ℝ) :
    overlap (reverse u) (reverse v) k h t = overlap u v k h t := by
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs =>
    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [exponent_flip, exponent_flip, jet_flip _ _ _ _ _ (Finset.mem_range.mp hr |> Nat.le_of_lt_succ)
    (Finset.mem_range.mp hs |> Nat.le_of_lt_succ), jet_flip _ _ _ _ _
    (Finset.mem_range.mp ha |> Nat.le_of_lt_succ) (Finset.mem_range.mp hb |> Nat.le_of_lt_succ),
    mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem contact_flip (p : ℕ) (u v : Pair) (t : ℝ) :
    contact p u.swap v.swap t = contact p u v t := by
  unfold contact
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.prodComm Bool Bool) _ _ fun a =>
    Fintype.sum_equiv (Equiv.prodComm Bool Bool) _ _ fun b => ?_
  have hm (x : Pair) (i : Side) :
      monomial x.swap (Equiv.prodComm Bool Bool i) = reverse (monomial x i) := rfl
  have hs (x : Pair) (i : Side) :
      scale x.swap (Equiv.prodComm Bool Bool i) t = scale x i t := mul_comm _ _
  simp only [hm, hs, overlap_flip]

end
end FQHEResearch.StaticD03.Chart