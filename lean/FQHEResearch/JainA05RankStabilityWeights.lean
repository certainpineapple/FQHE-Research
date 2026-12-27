import FQHEResearch.JainA05RankStabilityPaired

/-! Paper I, §11. Exterior weights and the low-output truncation.
For a raising word, each intermediate weight is bounded by the
output weight. This is enough when applying its transpose to a
low-weight covector. -/

open Matrix
namespace FQHEResearch.JainA05RankStability.Exterior

variable {K J : Type*} [LinearOrder K] [Fintype K]

def weight (w : K → ℕ) (s : Finset K) : ℕ := ∑ i ∈ s, w i

omit [Fintype K] in
private theorem elementary_transfer {t s : Finset K} {i j : K}
    (h : elementary i j t s ≠ 0) (w : K → ℕ) :
    w i ≤ weight w t ∧ weight w t + w j = weight w s + w i := by
  simp only [elementary, Matrix.of_apply] at h
  split_ifs at h with he
  · obtain ⟨hj, hi, rfl⟩ := he
    have hi' : i ∉ s.erase j := by
      rcases hi with hi | rfl
      · exact fun hm => hi (Finset.mem_erase.mp hm).2
      · exact Finset.not_mem_erase _ _
    have hs := Finset.sum_erase_add _ w hj
    unfold weight
    rw [Finset.sum_insert hi']
    omega
  · exact False.elim (h rfl)

theorem rho_weight (w : K → ℕ) (R : Matrix K K ℂ) (d : ℕ)
    (hr : ∀ i j, R i j ≠ 0 → w i = w j + d)
    {t s : Finset K} (h : rho R t s ≠ 0) :
    weight w t = weight w s + d := by
  by_contra he
  apply h
  simp only [rho, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : R i j = 0
  · rw [hij, zero_mul]
  by_cases ht : elementary i j t s = 0
  · rw [ht, mul_zero]
  have hw := (elementary_transfer ht w).2
  have hv := hr i j hij
  omega

theorem word_weight (w : K → ℕ) (R : J → Matrix K K ℂ) (d : J → ℕ)
    (hr : ∀ a i j, R a i j ≠ 0 → w i = w j + d a) (u : List J)
    {t s : Finset K} (h : word R u t s ≠ 0) :
    weight w t = weight w s + (u.map d).sum := by
  induction u generalizing t with
  | nil =>
    have ht : t = s := by
      by_contra ht
      simp [word, Matrix.one_apply, ht] at h
    simp [ht]
  | cons a u ih =>
    by_contra he
    apply h
    change (rho (R a) * word R u) t s = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : rho (R a) t b = 0
    · rw [hb, zero_mul]
    by_cases hbs : word R u b s = 0
    · rw [hbs, mul_zero]
    have h₁ := rho_weight w _ _ (hr a) hb
    have h₂ := ih hbs
    simp only [List.map_cons, List.sum_cons] at he
    omega

private theorem rho_low {w : K → ℕ} {R Q : Matrix K K ℂ} {D : ℕ}
    (he : ∀ i j, w i ≤ D → R i j = Q i j) {t : Finset K} (ht : weight w t ≤ D)
    (s : Finset K) : rho R t s = rho Q t s := by
  simp only [rho, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : elementary i j t s = 0
  · rw [h, mul_zero, mul_zero]
  rw [he i j ((elementary_transfer h w).1.trans ht)]

theorem word_low {w : K → ℕ} {R Q : J → Matrix K K ℂ} {D : ℕ} (d : J → ℕ)
    (hr : ∀ a i j, R a i j ≠ 0 → w i = w j + d a)
    (he : ∀ a i j, w i ≤ D → R a i j = Q a i j)
    (u : List J) {t : Finset K} (ht : weight w t ≤ D) (s : Finset K) :
    word R u t s = word Q u t s := by
  induction u generalizing t with
  | nil => rfl
  | cons a u ih =>
    change (rho (R a) * word R u) t s = (rho (Q a) * word Q u) t s
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← rho_low (he a) ht b]
    by_cases hb : rho (R a) t b = 0
    · rw [hb, zero_mul, zero_mul]
    have hw := rho_weight w _ _ (hr a) hb
    rw [ih (by omega : weight w b ≤ D)]

theorem low_covector {w : K → ℕ} {R Q : J → Matrix K K ℂ} {D : ℕ} (d : J → ℕ)
    (hr : ∀ a i j, R a i j ≠ 0 → w i = w j + d a)
    (he : ∀ a i j, w i ≤ D → R a i j = Q a i j)
    (u : List J) (v : Finset K → ℂ) (hv : ∀ t, v t ≠ 0 → weight w t ≤ D) :
    (word R u)ᵀ *ᵥ v = (word Q u)ᵀ *ᵥ v := by
  funext s
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : v t = 0
  · rw [ht, mul_zero, mul_zero]
  rw [word_low d hr he u (hv t ht) s]

end FQHEResearch.JainA05RankStability.Exterior
