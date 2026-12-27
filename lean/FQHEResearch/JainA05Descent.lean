import FQHEResearch.JainA05TopBlock

/-! Paper I, §12. Removal of the top body order is valid simultaneously
on the target and on the whole A02 kernel. No cancellation between
different orders can avoid the degeneracy. -/

namespace FQHEResearch.JainA05Descent
open JainA02PhysicalHilbert JainA02FluxBasis JainA02OriginalEq13
open JainA01OriginalHamiltonian JainA05Eigenspace JainA05BodySum
open JainA05Uniform JainA05TopBlock JainA10Window

variable {k p r T : ℕ} {b E : ℂ} {B : Terms (N k) (flux k p)} {A : Blocks (flux k p)}

def Kills (k p r : ℕ) (B : Terms (N k) (flux k p)) : Prop :=
  ∀ f : Z k p, ∀ S ∈ bodySets (N k) r, B S (toSphere k p f) = 0

theorem termwise (hp : 1 ≤ p) (hr : ∀ q, 1 ≤ q → q ≤ 4 → Ready k p T q)
    (h5 : r ≤ 5) (ha : Uniform p r T B A)
    (he : interaction r b B (target k p hp) = E • target k p hp) : Kills k p r B := by
  induction r with
  | zero => intro f S hS; rw [body_mem] at hS; omega
  | succ q ih =>
    by_cases hq : 1 ≤ q
    · have hz := top_subset hp hq (by omega : q ≤ 4) (hr q hq (by omega)) ha he
      have hl := (interaction_step b E B (target k p hp)
        (hz ⟨physicalNative k p,native_mem k p hp⟩)).mp he
      have h := ih (by omega) (ha.mono (Nat.le_succ _)) hl
      intro f S hS
      by_cases hs : S.card = q+1
      · exact hz f S hs
      rw [body_mem] at hS
      exact h f S (body_mem.mpr ⟨hS.1,by omega⟩)
    · intro f S hS
      rw [body_mem] at hS
      omega

theorem Kills.scalar (hz : Kills k p r B) (b : ℂ) (f : Z k p) :
    interaction r b B (toSphere k p f) = b • toSphere k p f := by
  rw [interaction_apply,Finset.sum_eq_zero (hz f),add_zero]

theorem Kills.energy (hz : Kills k p r B) (hp : 1 ≤ p)
    (he : interaction r b B (target k p hp) = E • target k p hp) : E = b := by
  have hm : E • target k p hp = b • target k p hp :=
    he.symm.trans (hz.scalar b ⟨physicalNative k p,native_mem k p hp⟩)
  exact (smul_left_injective ℂ (target_ne k p hp)) hm

end FQHEResearch.JainA05Descent
