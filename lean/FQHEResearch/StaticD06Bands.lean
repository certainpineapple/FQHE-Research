import FQHEResearch.StaticD06Local
import FQHEResearch.StaticD06Candidates

/-! Occupation coordinates on the three matching bands of (D.28).
At M > 2B the inter-pair mode has strictly more than M/2 quanta.
The two remaining occupations are the ordered internal pair degrees. -/

namespace FQHEResearch.StaticD06
noncomputable section

def cutoff (p : ℕ) := 3 * (p + 3) - 2
abbrev Slot := I × ℕ × ℕ
abbrev Band := Slot → ℂ

def slots (p : ℕ) : Finset Slot :=
  Finset.univ ×ˢ (((Finset.range (cutoff p + 1)) ×ˢ (Finset.range (cutoff p + 1))).filter
    fun t => t.1 + t.2 ≤ cutoff p)

theorem mem_slots {p : ℕ} {t : I} {j k : ℕ} :
    (t,j,k) ∈ slots p ↔ j+k ≤ cutoff p := by
  simp only [slots, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
    Finset.mem_univ, true_and]
  omega

def χ (p : ℕ) (t : I) : ℂ := if t = 1 then (-1:ℂ)^(p-1) else 1
def sign (ε : ℕ) : ℂ := if ε = 0 then 1 else -1

theorem sign_sq (ε : ℕ) : sign ε * sign ε = 1 := by
  unfold sign
  split <;> simp

structure Statistics (p ε : ℕ) (x : Band) : Prop where
  support : ∀ t j k, x (t,j,k) ≠ 0 →
    j+k ≤ cutoff p ∧ j % 2 = (p-1) % 2 ∧ k % 2 = (p-1) % 2
  exchange : ∀ t j k, x (t,k,j) = sign ε * x (t,j,k)
  permute : ∀ t j k, x (t,j,k) = χ p t * x (0,j,k)

theorem Statistics.diagonal {p ε : ℕ} {x : Band} (h : Statistics p ε x)
    {t : I} {j : ℕ} (hn : x (t,j,j) ≠ 0) : ε = 0 := by
  by_contra he
  have hs := h.exchange t j j
  rw [sign, if_neg he, neg_one_mul] at hs
  have hz : (2:ℂ) * x (t,j,j) = 0 := by rw [two_mul, ← sub_neg_eq_add, ← hs, sub_self]
  exact (mul_ne_zero (by norm_num) hn) hz

def bandMass (p : ℕ) (x : Band) := ∑ s ∈ slots p, ‖x s‖^2

def bandEnergy (p : ℕ) (x : Band) :=
  ∑ s ∈ slots p, localExcess p s.2.1 s.2.2 (x s)

theorem prediction_nonneg {p : ℕ} (hp : 3 ≤ p) (ε : ℕ) : 0 ≤ prediction p ε := by
  obtain ⟨a,b,_,he⟩ := (peak_spec hp ε).1
  rw [prediction,← he]
  exact mul_nonneg (scale_pos p).le (excess_nonneg _ _ _)

theorem local_zero (p j k : ℕ) : localExcess p j k 0 = 0 := by
  rcases lt_or_ge k p with hk|hk
  · rcases lt_or_ge j p with hj|hj
    · simp [local_value hj hk]
    · rw [local_swap,local_cutoff k hj]
  · exact local_cutoff j hk _

theorem local_nonneg (p j k : ℕ) (z : ℂ) : 0 ≤ localExcess p j k z := by
  rcases lt_or_ge k p with hk|hk
  · rcases lt_or_ge j p with hj|hj
    · rw [local_value hj hk]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (scale_pos p).le (excess_nonneg _ _ _))
    · rw [local_swap,local_cutoff k hj]
  · rw [local_cutoff j hk]

theorem band_nonneg (p : ℕ) (x : Band) : 0 ≤ bandEnergy p x :=
  Finset.sum_nonneg fun _ _ => local_nonneg _ _ _ _

end
end FQHEResearch.StaticD06
