import FQHEResearch.StaticD06Candidates

/-! Only degrees up to six are needed to test the normalized maxima.
All matrices in this window stabilize as soon as p ≥ 11. -/

namespace FQHEResearch.StaticD06
noncomputable section

def WindowMax (p ε a b : ℕ) (q : ℝ) : Prop :=
  Allowed p ε a b ∧ b ≤ 6 ∧ excess p a b = q ∧
  ∀ j k, Allowed p ε j k → k ≤ 6 → excess p j k ≤ q

theorem gram_stable {p t j : ℕ} (hp : 11 ≤ p) (ht : 11 ≤ t) (hj : j ≤ 6) :
    gram p j = gram t j := by
  funext i l
  simp only [gram, if_pos (show j+2 ≤ p-1 by omega), if_pos (show j+4 ≤ p-1 by omega),
    if_pos (show j+2 ≤ t-1 by omega), if_pos (show j+4 ≤ t-1 by omega)]

theorem excess_stable {p t j k : ℕ} (hp : 11 ≤ p) (ht : 11 ≤ t) (hj : j ≤ 6) (hk : k ≤ 6) :
    excess p j k = excess t j k := by
  unfold excess together coupled e single
  rw [gram_stable hp ht hj, gram_stable hp ht hk]

theorem WindowMax.transfer {p t ε a b : ℕ} {q : ℝ}
    (h : WindowMax t ε a b q) (ht : 11 ≤ t) (hp : 11 ≤ p) (he : p % 2 = t % 2) :
    WindowMax p ε a b q := by
  obtain ⟨ha,hb,hq,hu⟩ := h
  have h₁ : a ≤ 6 := ha.1.trans hb
  refine ⟨?_,hb,(excess_stable hp ht h₁ hb).trans hq,?_⟩
  · unfold Allowed at *
    omega
  · intro j k hjk hk
    rw [excess_stable hp ht (hjk.1.trans hk) hk]
    apply hu j k _ hk
    unfold Allowed at *
    omega

end
end FQHEResearch.StaticD06
