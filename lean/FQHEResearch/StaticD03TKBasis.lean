import FQHEResearch.StaticD03TKEntries

/-! The sorted TK tables exhaust all allowed orbital assignments.
The finite search below runs over the two levels and all seven guiding
degrees, before any quotient by permutations. -/

namespace FQHEResearch.StaticD03.TK

variable {s m r : ℕ}

def toOrb (i : Fin 14) : Chart.Orb := (decide (7 ≤ i.val),i.val % 7)

theorem toOrb_surj (o : Chart.Orb) (h : o.2 ≤ 6) : ∃ i, toOrb i = o := by
  obtain ⟨a,k⟩ := o
  change k ≤ 6 at h
  cases a
  · exact ⟨⟨k,by omega⟩, by simp [toOrb, Nat.mod_eq_of_lt (show k < 7 by omega), show ¬7 ≤ k by omega]⟩
  · exact ⟨⟨k+7,by omega⟩, by simp [toOrb, Nat.mod_eq_of_lt (show k < 7 by omega)]⟩

theorem no_repeat {d : ℕ} (w : Chart.Word s) (h : Chart.Eligible 1 d w) :
    Function.Injective w := by
  intro i j he
  by_contra hi
  have ht : w ∘ Equiv.swap i j = w := by
    funext r
    by_cases h₁ : r = i
    · simp [h₁, he]
    by_cases h₂ : r = j
    · simp [h₂, he]
    simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have h' := h.2 _ ht
  norm_num [Chart.exchange, Equiv.Perm.sign_swap hi] at h'

theorem separated_of_list (w : Fin r → Chart.Word s) (f : Fin m → Sn s) (a : Fin m → ℤ)
    (hf : Listing s m f a) (h : ∀ i j k, (∀ t, w i (f k t) = w j t) → i = j ∧ a k = 1) :
    Chart.Separated 1 w := by
  intro i j σ he
  obtain ⟨k,rfl⟩ := hf.bij.2 σ
  obtain ⟨hi,hk⟩ := h i j k (congrFun he)
  exact ⟨hi, (hf.character k).symm.trans (by rw [hk, Int.cast_one])⟩

def code₂ (a b : Fin 14) : Chart.Word 2 := ![toOrb a, toOrb b]
def code₃ (a b c : Fin 14) : Chart.Word 3 := ![toOrb a, toOrb b, toOrb c]

def lev (o : Chart.Orb) : ℕ := if o.1 then 1 else 0

theorem weight₂ (w : Chart.Word 2) : Chart.Weight 1 w ↔
    (w 0).2 + (w 1).2 = 1 + (lev (w 0) + lev (w 1)) := by
  simp only [Chart.Weight, Plane.bars, lev, Fin.sum_univ_two]

theorem weight₃ (w : Chart.Word 3) : Chart.Weight 3 w ↔
    (w 0).2 + (w 1).2 + (w 2).2 = 3 + (lev (w 0) + lev (w 1) + lev (w 2)) := by
  simp only [Chart.Weight, Plane.bars, lev, Fin.sum_univ_three]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem cover₂ : ∀ a b : Fin 14, a ≠ b →
    (toOrb a).2 + (toOrb b).2 = 1 + (lev (toOrb a) + lev (toOrb b)) →
    ∃ i, ∃ k, ∀ t, southWord i (perm₂ k t) = code₂ a b t := by decide +kernel

theorem cover₃ : ∀ a b c : Fin 14, a ≠ b → a ≠ c → b ≠ c →
    (toOrb a).2 + (toOrb b).2 + (toOrb c).2 =
      3 + (lev (toOrb a) + lev (toOrb b) + lev (toOrb c)) →
    ∃ i, ∃ k, ∀ t, northWord i (perm₃ k t) = code₃ a b c t := by
  intro a
  fin_cases a <;> decide +kernel

end FQHEResearch.StaticD03.TK