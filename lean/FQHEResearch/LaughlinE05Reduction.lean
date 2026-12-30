import FQHEResearch.LaughlinE05PureSeries
import Mathlib.Tactic.Choose

/-! Independence of the first a generators through weight 2L.
After setting the last elementary coordinate to zero, the smaller
alphabet forces every multiplier to be divisible by that coordinate. -/

namespace FQHEResearch.LaughlinE05
open MvPolynomial Finset
noncomputable section

variable {K : Type} [Field K] {a r L : ℕ}

def FreeAt (K : Type) [Field K] (a r L : ℕ) : Prop :=
  ∀ (n : ℤ), n ≤ 2*(L:ℤ) → ∀ p : ℕ → Coord K,
    (∀ i, i < a → Pure (n-(L+i:ℕ)) (p i)) →
    (∑ i ∈ range a, p i * gen K a r (L+i)) = 0 →
    ∀ i, i < a → p i = 0

theorem free_zero (K : Type) [Field K] (a r : ℕ) : FreeAt K a r 0 := by
  intro n hn p hp hs i hi
  have hz (j : ℕ) (hj : j < a) (h : j ≠ 0) : p j = 0 :=
    pure_neg (hp j hj) (by omega)
  by_cases h : i = 0
  · subst i
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hi)] at hs
    · simpa using hs
    · intro j hj hj0
      rw [hz j (mem_range.mp hj) hj0,zero_mul]
  exact hz i hi h

theorem free_one [CharZero K] (hr : 0 < r) (L : ℕ) : FreeAt K 1 r L := by
  intro n _ p _ hs i hi
  have hz := gen_one_var_ne (K := K) hr L
  simp only [sum_range_one,Nat.add_zero] at hs
  rw [show i = 0 by omega]
  exact (mul_eq_zero.mp hs).resolve_right hz

theorem first_divisible (hf : FreeAt K a r (L+1)) {n : ℤ} (hn : n ≤ 2*((L+1:ℕ):ℤ))
    {p : ℕ → Coord K} {z : Coord K}
    (hp : ∀ i, i < a → Pure (n-(L+1+i:ℕ)) (p i))
    (hs : z * X (a+1) * gen K (a+1) r L +
      ∑ i ∈ range a, p i * gen K (a+1) r (L+1+i) = 0)
    (i : ℕ) (hi : i < a) : X (a+1) ∣ p i := by
  have h := congrArg (eraseVar (a+1)) hs
  simp only [map_add,map_mul,eraseVar_X,if_true,mul_zero,zero_mul,
    zero_add,map_sum,erase_gen,map_zero] at h
  have he := hf n hn (fun j => eraseVar (a+1) (p j))
    (fun j hj => eraseVar_pure _ (hp j hj)) h i hi
  simpa only [he,sub_zero] using eraseVar_dvd (a+1) (p i)

theorem first_unique (ha : 0 < a) (hf : FreeAt K a r (L+1)) (hg : FreeAt K (a+1) r L)
    {n : ℤ} (hn : n ≤ 2*((L+1:ℕ):ℤ)) {p : ℕ → Coord K} {z : Coord K}
    (hp : ∀ i, i < a → Pure (n-(L+1+i:ℕ)) (p i))
    (hz : Pure (n-(L+1+a:ℕ)) z)
    (hs : z * X (a+1) * gen K (a+1) r L +
      ∑ i ∈ range a, p i * gen K (a+1) r (L+1+i) = 0) :
    z = 0 ∧ ∀ i, i < a → p i = 0 := by
  have hd := first_divisible hf hn hp hs
  choose! q hq using hd
  let f : ℕ → Coord K := fun i => Nat.casesOn i z q
  have hq' (j : ℕ) (hj : j < a) : p j = q j * X (a+1) := by
    rw [mul_comm]
    exact hq j hj
  have hf' (i : ℕ) (hi : i < a+1) : Pure (n-(a+1:ℕ)-(L+i:ℕ)) (f i) := by
    cases i with
    | zero =>
      rw [show n-(a+1:ℕ)-(L+0:ℕ) = n-(L+1+a:ℕ) by omega]
      exact hz
    | succ i =>
      have h := hp i (by omega)
      rw [hq' i (by omega)] at h
      have h' := pure_factor h (isWeightedHomogeneous_X K wt (a+1)) (X_ne_zero _)
      unfold wt at h'
      rw [show n-(a+1:ℕ)-(L+i.succ:ℕ) = n-(L+1+i:ℕ)-(a+1:ℕ) by omega]
      exact h'
  have hsum : ∑ i ∈ range (a+1), f i * gen K (a+1) r (L+i) = 0 := by
    apply mul_left_cancel₀ (X_ne_zero (a+1))
    rw [mul_zero,sum_range_succ',add_comm _ (f 0 * _),mul_add,mul_sum]
    refine Eq.trans ?_ hs
    congr 1
    · change X (a+1) * (z * gen K (a+1) r L) = _
      ring
    · apply sum_congr rfl
      intro i hi
      rw [hq' i (mem_range.mp hi),show L+1+i=L+i.succ by omega]
      change X (a+1) * (q i * _) = _
      ring
  have hv := hg _ (by omega) f hf' hsum
  refine ⟨hv 0 (by omega), fun i hi => ?_⟩
  have he : q i = 0 := hv (i+1) (by omega)
  rw [hq' i hi,he,zero_mul]

end
end FQHEResearch.LaughlinE05
