import FQHEResearch.StaticD03Reorder
import FQHEResearch.StaticD03World

/-! Completeness of the orbital parametrization before elimination.
A word with nontrivial stabilizer character has zero statistics
projection. Every other core occupation occurs in the tensor basis. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Equiv
noncomputable section

variable {N d e l : ℕ} {S : Type} [Fintype S] [DecidableEq S]

def admitted (p : ℕ) (w : S → Orb) :=
  ∀ σ : Perm S, w ∘ σ = w → character p σ = 1

theorem admitted_perm {p : ℕ} {w : S → Orb} (hw : admitted p w) (τ : Perm S) :
    admitted p (w ∘ τ) := by
  intro σ h
  have he : w ∘ (τ * σ * τ⁻¹) = w := by
    funext i
    have h' := congrFun h (τ.symm i)
    simpa [Perm.mul_apply] using h'
  have ht := hw _ he
  rw [character_mul, character_mul, mul_comm (character p τ), mul_assoc,
    ← character_mul, mul_inv_cancel, character_one, mul_one] at ht
  exact ht

theorem admitted_join (x : Word 3) (z : Word 2) (hw : admitted (l+1) (join N x z))
    (hx : Weight d x) (hz : Weight e z) : Eligible l d x ∧ Eligible l e z := by
  refine ⟨⟨hx,fun σ h => ?_⟩,⟨hz,fun τ h => ?_⟩⟩
  · have he : join N x z ∘ bothPerm (σ,1) = join N x z := by
      funext i
      cases i with
      | inl i => exact congrFun h i
      | inr => rfl
    have ht := hw _ he
    rw [character_both, character_one, mul_one] at ht
    exact ht
  · have he : join N x z ∘ bothPerm (1,τ) = join N x z := by
      funext i
      cases i with
      | inl => rfl
      | inr i => exact congrArg (mirror N) (congrFun h i)
    have ht := hw _ he
    rw [character_both, character_one, one_mul] at ht
    exact ht

theorem reorder {w : Five → Orb} (hw : legal N w) (ha : admitted (l+1) w)
    (hc : core (N+2) (d+3) (e+2) (ledger w)) :
    ∃ x : Word 3, ∃ z : Word 2, ∃ σ : Perm Five,
      Eligible l d x ∧ Eligible l e z ∧ join N x z = w ∘ σ := by
  obtain ⟨σ,hl,hr⟩ := separate (d+3) w hc.2.2.1
  let x : Word 3 := fun i => w (σ (.inl i))
  let z : Word 2 := fun i => mirror N (w (σ (.inr i)))
  have he : join N x z = w ∘ σ := by
    funext i
    cases i with
    | inl => rfl
    | inr i => exact mirror_twice (hw _)
  have hm : core (N+2) (d+3) (e+2) (ledger (join N x z)) := by
    rw [he,ledger_perm]
    exact hc
  have hr' (j) : ¬ deficit (mirror N (z j)) ≤ d+3 := by
    rw [show mirror N (z j) = w (σ (.inr j)) from mirror_twice (hw _)]
    exact hr j
  obtain ⟨hx,hz⟩ := ordered_weight x z (fun _ => valid_mirror _ _) hl hr' hm
  obtain ⟨h₁,h₂⟩ := admitted_join x z (show admitted (l+1) (join N x z)
    by rw [he]; exact admitted_perm ha σ) hx hz
  exact ⟨x,z,σ,h₁,h₂,he⟩

end
end FQHEResearch.StaticD03.Sphere