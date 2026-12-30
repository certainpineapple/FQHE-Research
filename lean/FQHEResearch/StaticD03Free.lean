import FQHEResearch.StaticD03CoverBasis
import FQHEResearch.StaticD03Normalization

/-! Equivalence of the occupation coefficient constraints with fixing
precisely the all-LLL amplitudes. The exterior has only high directions. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Equiv Filter
noncomputable section
open scoped Classical

variable {l d e N : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : Plane.P 3} {g : Plane.P 2} (A : Sector l d f ι) (B : Sector l e g κ)

def bare (N : ℕ) : Labels ι κ N d e → ℂ :=
  Sum.elim (fun a => (productInput A B a : ℂ)) (fun _ => 0)

theorem inside_low (a : ι × κ) :
    ¬ high (inside A B N a) ↔ a.1 ∈ lowest A.words ∧ a.2 ∈ lowest B.words := by
  simp [high, inside, join, lowest, Sum.forall, Sum.exists, mirror]

theorem constraints (z : Labels ι κ N d e → ℂ) :
    z ∈ lifts A B N ↔ ∀ i, ¬ high (globalWord A B N i) → z i = bare A B N i := by
  constructor
  · intro h i hi
    cases i with
    | inl a =>
      obtain ⟨hu,hv⟩ := (inside_low A B a).mp hi
      exact h _ hu _ hv
    | inr w => exact (hi w.property.2.2).elim
  · intro h i hi j hj
    exact h (.inl (i,j)) ((inside_low A B (i,j)).mpr ⟨hi,hj⟩)

theorem free_cover (w : Five → Orb) (hw : legal N w) (hh : high w) :
    (∀ x, fullEntry (l+1) N x w = 0) ∨
    ∃ a : Labels ι κ N d e, ∃ σ : Perm Five, globalWord A B N a ∘ σ = w ∧
      high (globalWord A B N a) ∧
      ∀ z : Labels ι κ N d e → ℂ, z ∈ lifts A B N → ∀ c : ℂ,
        (fun i => if i = a then c else z i) ∈ lifts A B N := by
  classical
  by_cases ha : admitted (l+1) w
  · obtain ⟨a,σ,he⟩ := lift_cover A B w hw ha hh
    have hi : high (globalWord A B N a) := by
      obtain ⟨i,h⟩ := hh
      exact ⟨σ i,by rw [← he] at h; exact h⟩
    refine .inr ⟨a,σ,he,hi,fun z hz c => (constraints A B _).mpr ?_⟩
    intro i hl
    have : i ≠ a := fun h => hl (h.symm ▸ hi)
    rw [if_neg this]
    exact (constraints A B z).mp hz i hl
  · exact .inl fun x => forbidden _ _ x w ha

end
end FQHEResearch.StaticD03.Sphere