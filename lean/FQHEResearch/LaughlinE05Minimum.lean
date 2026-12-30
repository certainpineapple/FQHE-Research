import FQHEResearch.LaughlinE05Solvability
import FQHEResearch.LaughlinE05Conditions

namespace FQHEResearch.LaughlinE05
noncomputable section

variable {m r L flux p a : ℕ}

def target (L : ℕ) (hm : m+1=2*r) (a : ℕ) : Submodule ℝ (State a L) :=
  if a = 0 then ⊤ else windowSupport a m L hm

theorem target_pos (hm : m+1=2*r) (ha : 0 < a) :
    target L hm a = windowSupport a m L hm := if_neg ha.ne'

theorem target_one (L : ℕ) (hm : m+1=2*r) : target L hm 1 = ⊤ := by
  rw [target_pos hm (by omega)]
  apply top_unique
  intro x _
  apply (mem_windowSupport (by omega) hm x).mpr
  intro q hq
  have hd : FQHEResearch.LaughlinE04.delta 1 = 1 := by
    simp [FQHEResearch.LaughlinE04.delta,FQHEResearch.LaughlinE04.deltaAt]
  have hz := (relations_iff (by omega) hm q).mp hq
  have he : theta 1 L q = 0 := by
    rw [ker_theta (by omega),relations_iff (show 0 < 1 by omega) (show 1+1=2*1 by rfl)]
    rw [FQHEResearch.LaughlinE04.readout_zero] at hz ⊢
    simpa only [hd,one_pow] using hz
  rw [he]
  rfl

theorem target_closed (hf : L ≤ flux) (hm : m+1=2*r) : Closed flux (target L hm) := by
  intro a _ x hx i
  rw [remove_mem hf]
  by_cases ha : a = 0
  · simp [target,ha]
  rw [target_pos hm (by omega : 0 < a+1)] at hx
  rw [target_pos hm (by omega : 0 < a)]
  exact ⟨contract_mem (by omega) hm hx.1 _,contract_mem (by omega) hm hx.2 _⟩

theorem sufficient_iff_generated (hf : L ≤ flux) (hm : m+1=2*r) :
    Sufficient flux p (target L hm) ↔ Generated r (L+1) p := by
  constructor
  · intro hs n hn hnL hp
    cases n with
    | zero => omega
    | succ a =>
      apply (no_new_iff (by omega : 0 < a) hm).mpr
      intro x hx
      have h := hs a hnL hp (x,0) (fun i => by
        rw [remove_mem hf,target_pos hm (by omega)]
        exact ⟨hx _,by simp⟩)
      rw [target_pos hm (by omega)] at h
      exact h.1
  · intro hg a ha hpa x hx
    by_cases hz : a = 0
    · subst a; simp [InSpace,target_one]
    have h := (no_new_iff (L := L) (by omega : 0 < a) hm).mp (hg (a+1) (by omega) ha hpa)
    rw [target_pos hm (by omega)]
    have hc (t : ℕ) :
        contract a L t x.1 ∈ windowSupport a m L hm ∧
        contract a L t x.2 ∈ windowSupport a m L hm := by
      by_cases ht : L < t
      · rw [contract_high _ ht,contract_high _ ht]; simp
      have hi := hx ⟨t,by omega⟩
      rw [remove_mem hf,target_pos hm (by omega)] at hi
      exact hi
    exact ⟨h _ (fun t => (hc t).1),h _ (fun t => (hc t).2)⟩

theorem minimum_order (hr : 2 ≤ r) (hl : 1 ≤ L) (hf : L ≤ flux) (hm : m+1=2*r) :
    Realizes flux p (target L hm) ↔ order r (L+1) ≤ p := by
  rw [realizes_iff (target_closed hf hm),sufficient_iff_generated hf hm,
    symmetric_order hr (by omega)]

end
end FQHEResearch.LaughlinE05
