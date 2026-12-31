import FQHEResearch.ChargedB09E0
import FQHEResearch.ChargedB09E1
import FQHEResearch.ChargedB09E2

/-! Injectivity of the combined contact and distinguishing observations
on the complete electronic highest-weight sectors. -/

namespace FQHEResearch.ChargedB09.Electronic

def Translation (x : ℕ → ℂ) :=
  ∀ a, good a = true → ChargedB06.eval x (derivative a) = 0

def Distinguishes (d : ℕ) (t : List Obs) (p : List Probe) :=
  ∀ x, Supported d x → Translation x →
    (∀ g ∈ t, raw x g = 0) → (∀ e ∈ p, x (word (electronic e)) = 0) → x = 0

theorem complete (s : System) (t : List Obs) (p : List Probe) (hv : s.Valid)
    (he : s.tests = tests t p)
    (ht : ∀ g ∈ t, (∃ a, g = one a) ∨
      ∃ a b c, c ∈ p ∧ g = [(49,a),(283,b),(-20,c)]) :
    Distinguishes s.D t p := by
  intro x hx hu ha hb
  apply s.separates hv hx
  intro q
  rw [he, equation]
  split
  · dsimp only
    split
    · exact hu _ ‹_›
    · rfl
  · cases h : (tests t p)[q-1099511627776]? with
    | none => rfl
    | some r => exact redundant ht ha hb r (List.mem_of_getElem? h)

theorem singlet : Distinguishes 68 (contacts.map one) probes := by
  apply complete E0.proofData _ _ E0.valid rfl
  intro g hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  exact Or.inl ⟨a,rfl⟩

theorem vector : Distinguishes 67 L1.T L1.P := by
  apply complete E1.proofData _ _ E1.valid rfl
  intro g hg
  simp only [L1.T,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact Or.inl ⟨_,rfl⟩

theorem quadrupole : Distinguishes 66 L2.T L2.P := by
  apply complete E2.proofData _ _ E2.valid rfl
  intro g hg
  simp only [L2.T,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact Or.inl ⟨_,rfl⟩
          | exact Or.inr ⟨L2.e26,L2.e27,L2.e28,List.mem_cons_self,rfl⟩

end FQHEResearch.ChargedB09.Electronic
