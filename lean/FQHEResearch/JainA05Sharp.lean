import FQHEResearch.JainA05Minimality
import FQHEResearch.JainA05ParentUniform

/-! Paper I, §8. The sharp cutoff and body order for a simple
eigenvalue, with a single class of physical interactions on both
sides of the equivalence. -/

namespace FQHEResearch.JainA05Sharp
open JainA02OriginalEq13 JainA05BodySum JainA05Uniform JainA05AnyOrder
open JainA05Eigenspace JainA05Minimality JainA05ParentUniform

variable {k p T : ℕ}

/-- Some interaction of order at most r at this shell and cutoff
selects the projected state as a nondegenerate eigenvector. -/
def Selectable (k p r T : ℕ) (hp : 1 ≤ p) : Prop :=
  ∃ s ≤ r, ∃ (B : Terms (N k) (flux k p)) (A : Blocks (flux k p)),
    Uniform p s T B A ∧ CommonCutoff s T B ∧ ∃ b E : ℂ,
      interaction s b B (target k p hp) = E • target k p hp ∧
      Module.finrank ℂ (sector p (interaction s b B) E) = 1

theorem sharp_iff (hp : 1 ≤ p) (hsize : T+70*p+128 ≤ k+3) (r : ℕ) :
    Selectable k p r T hp ↔ 6 ≤ r ∧ 15*p+3 ≤ T := by
  constructor
  · rintro ⟨s,hS,B,A,ha,hc,b,E,he,hs⟩
    obtain ⟨h₆,ht⟩ := necessary hp hsize (ha.mono (min_le_left s 5))
      (high_of_common hc) he hs
    exact ⟨h₆.trans hS,ht⟩
  · rintro ⟨hr,ht⟩
    obtain ⟨B,A,ha,hc,_,hl,hs⟩ := uniform_suffices k p hp ht
    refine ⟨6,hr,B,A,ha,hc,0,0,?_,hs⟩
    have hm : target k p hp ∈ sector p (interaction 6 0 B) 0 := by
      rw [hl]
      exact Submodule.mem_span_singleton_self _
    exact ((sector_mem p _ _ (ZtoFlux k p
      ⟨JainA01OriginalHamiltonian.physicalNative k p,native_mem k p hp⟩)).mp hm).1

end FQHEResearch.JainA05Sharp
