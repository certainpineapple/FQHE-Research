import FQHEResearch.JainA05Descent

/-! Paper I, §8, (min:inclusion). E equals the scalar term and the
full A02 singlet space survives in the physical exchange sector. -/

namespace FQHEResearch.JainA05Inclusion
open JainA02PhysicalHilbert JainA02FluxBasis JainA02OriginalEq13 JainA02PhysicalH0
open JainA05Eigenspace JainA05BodySum JainA05Uniform JainA05Descent JainA10Window

variable {k p r T : ℕ} {b E : ℂ} {B : Terms (N k) (flux k p)} {A : Blocks (flux k p)}

structure Degeneracy (k p r : ℕ) (b E : ℂ) (B : Terms (N k) (flux k p)) : Prop where
  energy : E = b
  termwise : Kills k p r B
  inclusion : ∀ g : ℕ → ℝ, (∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) →
    sector (m:=N k) (M:=flux k p) p (H0 p g) 0 ≤ sector p (interaction r b B) E
  dimension : (N k+1+2)/4 ≤ Module.finrank ℂ (sector p (interaction r b B) E)

theorem degeneracy_of_kills (hp : 1 ≤ p) (hz : Kills k p r B)
    (he : interaction r b B (target k p hp) = E • target k p hp) :
    Degeneracy k p r b E B := by
  have hb := hz.energy hp he
  have hm (f : Z k p) : interaction r b B (toSphere k p f) = E • toSphere k p f :=
    (hz.scalar b f).trans (by rw [hb])
  refine ⟨hb,hz,?_,sector_bound k p hp _ _ hm⟩
  intro g hg x hx
  obtain ⟨f,rfl⟩ := (physicalEquiv (N k) (flux k p)).surjective x
  obtain ⟨h0,hs⟩ := (sector_mem p _ _ f).mp hx
  rw [zero_smul] at h0
  have hf := (physical_kernel_iff_Z k p g hg f).mpr ⟨hs,h0⟩
  exact (sector_mem p _ _ f).mpr ⟨hm ⟨f.val,hf⟩,hs⟩

/-- Uniformity, cutoff and rotational invariance are imposed at the
one shell under consideration. No relation between different sizes. -/
def Obstruction (k p T : ℕ) (hp : 1 ≤ p) : Prop :=
  ∀ r ≤ 5, ∀ (B : Terms (N k) (flux k p)) (A : Blocks (flux k p)), Uniform p r T B A →
    ∀ b E : ℂ, interaction r b B (target k p hp) = E • target k p hp →
      Degeneracy k p r b E B

theorem obstruction (hp : 1 ≤ p) (hr : ∀ q, 1 ≤ q → q ≤ 4 → Ready k p T q) :
    Obstruction k p T hp := by
  intro r h5 B A ha b E he
  exact degeneracy_of_kills hp (termwise hp hr h5 ha he) he

end FQHEResearch.JainA05Inclusion
