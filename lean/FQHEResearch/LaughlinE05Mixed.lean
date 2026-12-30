import FQHEResearch.LaughlinE05Hamiltonian

/-! Exclusion of cancellations between different interaction orders.
This part needs neither positivity nor any special choice of local matrices. -/

namespace FQHEResearch.LaughlinE05
open Finset
noncomputable section

variable {L p j a flux : ℕ} {h : ∀ n, Block n L}
  {W : ∀ n, Submodule ℝ (State n L)}

def Closed (flux : ℕ) (W : ∀ n, Submodule ℝ (State n L)) : Prop :=
  ∀ n, n+1 ≤ L+1 → ∀ x, InSpace (W (n+1)) x →
    ∀ i, InSpace (W n) (remove flux i x)

def Sufficient (flux p : ℕ) (W : ∀ n, Submodule ℝ (State n L)) : Prop :=
  ∀ n, n+1 ≤ L+1 → p < n+1 → ∀ x,
    (∀ i, InSpace (W n) (remove flux i x)) → InSpace (W (n+1)) x

theorem lift_kills (x : Ket (a+1) L) (hj : j < a+1)
    (hk : ∀ i, Kills (liftTerm flux j h a) (remove flux i x)) :
    Kills (liftTerm flux j h (a+1)) x := by
  intro y
  simp only [liftTerm,if_neg hj.ne,if_pos hj]
  rw [sum_eq_zero,mul_zero]
  exact fun i _ => hk i _

theorem mixed_terms (hw : Closed flux W)
    (hz : ∀ a ≤ L+1, ∀ x, InSpace (W a) x → Kills (hamiltonian flux p h a) x)
    (a : ℕ) (ha : a ≤ L+1) (x : Ket a L) (hx : InSpace (W a) x)
    (j : ℕ) (hj : j ≤ p) : Kills (liftTerm flux j h a) x := by
  induction a generalizing j with
  | zero =>
    by_cases he : j = 0
    · subst j
      intro y
      have hm := hz 0 ha x hx y
      rw [hamiltonian,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))] at hm
      · exact hm
      · exact fun i _ hi => by rw [lift_above h (by omega : 0 < i)]; rfl
    · rw [lift_above h (by omega : 0 < j)]
      exact fun _ => rfl
  | succ a ih =>
    have hl (k : ℕ) (hk : k ≤ p) (hka : k < a+1) :
        Kills (liftTerm flux k h (a+1)) x := by
      exact lift_kills x hka (fun i => ih (by omega) _ (hw a ha x hx i) k hk)
    rcases lt_trichotomy j (a+1) with hlt | he | hgt
    · exact hl _ hj hlt
    · intro y
      have hm := hz (a+1) ha x hx y
      rw [hamiltonian,sum_eq_single_of_mem j (mem_range.mpr (by omega))] at hm
      · exact hm
      · intro k hk hne
        have := mem_range.mp hk
        by_cases hka : k < a+1
        · exact hl _ (by omega) hka y
        · rw [lift_above h (by omega : a+1 < k)]; rfl
    · rw [lift_above h hgt]
      exact fun _ => rfl

theorem realizes_necessary (hw : Closed flux W) (hr : Realizes flux p W) :
    Sufficient flux p W := by
  obtain ⟨h,_,hh⟩ := hr
  have hz := mixed_terms (h := h) (p := p) hw
    (fun a ha x => ((hh a ha).2 x).mpr)
  intro n hn hp x hx
  apply ((hh (n+1) hn).2 x).mp
  intro y
  apply sum_eq_zero
  intro k hk
  have := mem_range.mp hk
  exact lift_kills (h := h) (j := k) x (by omega)
    (fun i => hz n (by omega) _ (hx i) k (by omega)) y

end
end FQHEResearch.LaughlinE05
