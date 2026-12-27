import FQHEResearch.JainA05HighBody

/-! Paper I, §8. Removing all higher-body summands on the true
zero-mode space commutes with testing the eigenvalue equation. -/

open scoped BigOperators
namespace FQHEResearch.JainA05BodySum
open FQHEResearch.JainA05Cutoff
open FQHEResearch.JainA05HighBody
open FQHEResearch.JainA08Occupation
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis

variable {N n M T : ℕ}

abbrev Terms (N M : ℕ) := ParticleSet N → SphereOp N M

def bodySets (N r : ℕ) : Finset (ParticleSet N) :=
  Finset.univ.filter (fun S => 2 ≤ S.card ∧ S.card ≤ r)

/-- Eq. (min:model) in the full Hilbert space. Uniformity under relabelling
and angular support are separate hypotheses on the family A. -/
noncomputable def interaction (r : ℕ) (b : ℂ) (A : Terms N M) : SphereOp N M :=
  b • LinearMap.id + ∑ S ∈ bodySets N r, A S

def CommonCutoff (r T : ℕ) (A : Terms N M) : Prop :=
  ∀ S ∈ bodySets N r, Truncated S T (A S)

theorem body_mem {r : ℕ} {S : ParticleSet N} :
    S ∈ bodySets N r ↔ 2 ≤ S.card ∧ S.card ≤ r := by simp [bodySets]

theorem interaction_apply (r : ℕ) (b : ℂ) (A : Terms N M) (x : H N M) :
    interaction r b A x = b • x + ∑ S ∈ bodySets N r, A S x := by
  simp only [interaction,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.sum_apply]

theorem interaction_eq_of_zero {r s : ℕ} (hs : s ≤ r) (b : ℂ) (A : Terms N M)
    (x : H N M) (hz : ∀ S ∈ bodySets N r, s < S.card → A S x = 0) :
    interaction r b A x = interaction s b A x := by
  rw [interaction_apply,interaction_apply]
  congr 1
  symm
  apply Finset.sum_subset
  · intro S hS
    rw [body_mem] at hS ⊢
    omega
  · intro S hS hn
    exact hz S hS (by rw [body_mem] at hS hn; omega)

theorem original_remove_high (hN : N+1 = 2*n) {p r : ℕ} (hp : 1 ≤ p)
    (hT : T < 15*p+3) (hr : 5 ≤ r)
    (b : ℂ) (A : Terms N (JainA08Root.flux n p)) (hA : CommonCutoff r T A)
    (g : ℕ → ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j)
    (f : FluxSpace N (JainA08Root.flux n p)) (hstat : Statistics p f.val)
    (hz : H0 p g (physicalEquiv _ _ f) = 0) :
    interaction r b A (physicalEquiv _ _ f) = interaction 5 b A (physicalEquiv _ _ f) :=
  interaction_eq_of_zero hr b A _ fun S hS h6 =>
    high_body_zero hN hp hT g hg f hstat hz S h6 _ (hA S hS)

/-- Successive removal of a top order only needs the surviving action
on the state being tested. It does not require nonnegative energies. -/
theorem interaction_step {r : ℕ} (b E : ℂ) (A : Terms N M) (x : H N M)
    (hz : ∀ S : ParticleSet N, S.card = r+1 → A S x = 0) :
    interaction (r+1) b A x = E • x ↔ interaction r b A x = E • x := by
  rw [interaction_eq_of_zero (Nat.le_succ r) b A x (fun S hS hs =>
    hz S (by rw [body_mem] at hS; omega))]

end FQHEResearch.JainA05BodySum
