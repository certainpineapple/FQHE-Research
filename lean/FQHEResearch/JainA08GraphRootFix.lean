import FQHEResearch.JainA08GraphRootRouting

/-! Once all slots and extra labels are prescribed, the remaining
freedom consists of independent pair flips. -/

namespace FQHEResearch.JainA08Graph

variable {h r : ℕ} {σ : Equiv.Perm (Vertex h r)}

theorem flips_slot (b : Slot h r → Bool) (v : Vertex h r) : slot (flips b v) = slot v := by
  change slot (exchange b v) = _
  rcases v with (s | i) | (s | i)
  · cases he : b s <;> simp [exchange,coreA,coreB,slot,left,right,he]
  · rfl
  · cases he : b s <;> simp [exchange,coreA,coreB,slot,left,right,he]
  · rfl

theorem flips_injective : Function.Injective (@flips h r) := by
  intro a b he
  funext s
  have H : exchange a (coreA s) = exchange b (coreA s) := DFunLike.congr_fun he (coreA s)
  cases ha : a s <;> cases hb : b s <;> simp [coreA,coreB,exchange,ha,hb] at H ⊢

private theorem maps_pair (hs : ∀ v, slot (σ v) = slot v)
    (ha : ∀ i, σ (extraA i) = extraA i) (hb : ∀ i, σ (extraB i) = extraB i)
    (s : Slot h r) (x : Vertex h r) (hx : x = coreA s ∨ x = coreB s) :
    σ x = coreA s ∨ σ x = coreB s := by
  have he : slot (σ x) = s := (hs x).trans (by rcases hx with rfl|rfl <;> rfl)
  rcases hσ : σ x with (t | i) | (t | i)
  · rw [hσ] at he; exact .inl (congrArg coreA he)
  · have hn := σ.injective (hσ.trans (ha i).symm)
    rcases hx with rfl|rfl <;> simp [coreA,coreB,extraA,extraB] at hn
  · rw [hσ] at he; exact .inr (congrArg coreB he)
  · have hn := σ.injective (hσ.trans (hb i).symm)
    rcases hx with rfl|rfl <;> simp [coreA,coreB,extraA,extraB] at hn

theorem flips_of_fixed (hs : ∀ v, slot (σ v) = slot v)
    (ha : ∀ i, σ (extraA i) = extraA i) (hb : ∀ i, σ (extraB i) = extraB i) :
    ∃ b, flips b = σ := by
  classical
  let b (s : Slot h r) := decide (σ (coreA s) = coreB s)
  have hp (s : Slot h r) :
      exchange b (coreA s) = σ (coreA s) ∧ exchange b (coreB s) = σ (coreB s) := by
    have hn := σ.injective.ne (show coreA s ≠ coreB s by simp [coreA,coreB])
    rcases maps_pair hs ha hb s _ (.inl rfl) with e | e <;>
      rcases maps_pair hs ha hb s _ (.inr rfl) with f | f <;>
      rw [e,f] at hn ⊢ <;> first | contradiction |
        simp [b,exchange,coreA,coreB,show σ (.inl (.inl s)) = _ from e]
  refine ⟨b,?_⟩
  ext v
  rcases v with (s|i)|(s|i)
  · exact (hp s).1
  · exact (ha i).symm
  · exact (hp s).2
  · exact (hb i).symm

theorem cancel_perm {I : Type*} {α β γ : Equiv.Perm I}
    (he : α.trans γ = β.trans γ) : α = β := by
  ext i
  exact γ.injective (DFunLike.congr_fun he i)

theorem restore_perm {I : Type*} {α β γ : Equiv.Perm I}
    (he : α = β.trans γ.symm) : α.trans γ = β := by
  rw [he]
  ext i
  simp

end FQHEResearch.JainA08Graph
