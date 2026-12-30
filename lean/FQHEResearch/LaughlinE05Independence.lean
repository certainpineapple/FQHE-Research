import FQHEResearch.LaughlinE05Reduction

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset
noncomputable section

variable {K : Type} [Field K] [CharZero K] {a r L : ℕ}

theorem coord_nat_ne {n : ℕ} (hn : 0 < n) : (n : Coord K) ≠ 0 :=
  (nat_unit hn).ne_zero

theorem free_step (ha : 0 < a) (hr : 0 < r)
    (hf : FreeAt K a r (L+1)) (hg : FreeAt K (a+1) r L) :
    FreeAt K (a+1) r (L+1) := by
  intro n hn p hp hs
  let k := L+1+a
  let c := k + (r-1)*(a+1)
  let f := fun i => factor K (a+1) r k (a-i)
  let q := fun i => p a * f i - (k : Coord K) * p i
  have hm : ∀ i, i < a → Pure (n-(L+1+i:ℕ)) (q i) := by
    intro i hi
    apply pure_sub
    · have h := (hp a (by omega)).mul (pure_factor_coeff K (a+1) r k (a-i))
      rw [show n-(L+1+a:ℕ)+(a-i:ℕ) = n-(L+1+i:ℕ) by omega] at h
      exact h
    · simpa only [zero_add] using (pure_cast (K := K) k).mul (hp i (by omega))
  have hz : Pure (n-(L+1+a:ℕ)) (p a * (c : Coord K)) := by
    simpa only [add_zero] using (hp a (by omega)).mul (pure_cast (K := K) c)
  have he : (c : Coord K) * X (a+1) * gen K (a+1) r L +
      ∑ i ∈ range (a+1), f i * gen K (a+1) r (L+1+i) = 0 := by
    have h := reverse_recurrence K hr (a+1) L
    rw [sum_range_succ',add_comm _ (factor _ _ _ _ _ * _),Nat.sub_zero,Nat.add_zero,
      show L+(a+1) = k by unfold k; omega,factor_last K _ _ (by omega)] at h
    convert h using 2
    apply sum_congr rfl
    intro i _
    rw [Nat.add_sub_add_right,show L+1+i=L+(i+1) by omega]

  have hq : p a * (c : Coord K) * X (a+1) * gen K (a+1) r L +
      ∑ i ∈ range a, q i * gen K (a+1) r (L+1+i) = 0 := by
    have ht : q a = 0 := by simp [q,f,factor_zero,mul_comm]
    calc
      _ = p a * (c : Coord K) * X (a+1) * gen K (a+1) r L +
          ∑ i ∈ range (a+1), q i * gen K (a+1) r (L+1+i) := by
            rw [sum_range_succ,ht,zero_mul,add_zero]
      _ = p a * ((c : Coord K) * X (a+1) * gen K (a+1) r L +
          ∑ i ∈ range (a+1), f i * gen K (a+1) r (L+1+i)) -
          (k : Coord K) * ∑ i ∈ range (a+1), p i * gen K (a+1) r (L+1+i) := by
            simp only [q,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,mul_add]
            ring
      _ = 0 := by rw [he,hs,mul_zero,mul_zero,sub_zero]
  obtain ⟨hu,hv⟩ := first_unique ha hf hg hn hm hz hq
  have hpa := (mul_eq_zero.mp hu).resolve_right (coord_nat_ne (by unfold c k; omega))
  intro i hi
  by_cases hi' : i = a
  · rw [hi',hpa]
  have h := hv i (by omega)
  unfold q at h
  rw [hpa,zero_mul,zero_sub,neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (coord_nat_ne (by unfold k; omega))

theorem free_at (K : Type) [Field K] [CharZero K] (hr : 0 < r)
    (ha : 0 < a) (L : ℕ) : FreeAt K a r L := by
  induction a, ha using Nat.le_induction generalizing L with
  | base => exact free_one hr _
  | succ a ha ih =>
    induction L with
    | zero => exact free_zero K _ _
    | succ L ihL => exact free_step ha hr (ih _) ihL

end
end FQHEResearch.LaughlinE05
