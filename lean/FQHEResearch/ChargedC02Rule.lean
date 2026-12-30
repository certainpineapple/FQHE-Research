import FQHEResearch.ChargedC02Channel

/-! Paper II, (C.8). The same local rule is embedded into every
particle number. The extra whole-set clause handles precisely the
case where no spectator remains in the tensor product. -/

open Filter
namespace FQHEResearch.ChargedC02
open JainA02OriginalEq13 JainA02FluxBasis JainA02PhysicalHilbert JainA08Occupation
open JainA05LocalRows JainA05Uniform JainA05Alternant JainA05Eigenspace
open JainA05BodySum JainA05Cutoff JainA10Window

variable {p r T n F : ℕ}

structure Rule (p r T : ℕ) where
  block : ∀ F, Blocks F
  term : ∀ n F, Terms n F
  scalar : ℕ → ℕ → ℂ
  algebraic : AlgebraicBlocks p r T block
  uniform : ∀ᶠ F in atTop, ∀ n, Uniform p r T (term n F) (block F)
  whole : ∀ᶠ F in atTop, ∀ n, 1 ≤ n → n+1 ≤ r → ∀ v : FluxSpace n F, Statistics p v.val →
    term n F Finset.univ (physicalEquiv n F v) = physicalEquiv n F (block F n v)

theorem cofinal_flux (p : ℕ) : Tendsto (fun k => flux k p) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop a] with k hk
  unfold flux
  omega

namespace Rule
variable (D : Rule p r T) (hp : 1 ≤ p)

noncomputable def hamiltonian (n F : ℕ) : SphereOp n F :=
  interaction r (D.scalar n F) (D.term n F)

def ClosedEigen : Prop :=
  ∀ᶠ k in atTop, ∃ E : ℂ, D.hamiltonian (N k) (flux k p) (target k p hp) = E • target k p hp

theorem closed_silent (he : D.ClosedEigen hp) :
    ∀ᶠ k in atTop, Silent p r (D.block (flux k p)) := by
  filter_upwards [he, ready_through hp T r, (cofinal_flux p).eventually D.uniform] with k hk hr ha
  obtain ⟨E,hE⟩ := hk
  exact closed_blocks hp hr (ha (N k)) hE

theorem silent (he : D.ClosedEigen hp) : ∀ᶠ F in atTop, Silent p r (D.block F) := by
  have hz := blocks_transfer hp D.algebraic (cofinal_flux p) (D.closed_silent hp he)
  filter_upwards [hz,D.uniform] with F hF h
  intro q hq hr
  exact ChargedC01.local_zero_of_cutoff hp ((h r).rotational q hq hr)
    ((h r).cutoff q hq hr) (hF q hq hr)

theorem termwise (he : D.ClosedEigen hp) :
    ∀ᶠ F in atTop, ∀ n, ∀ v : FluxSpace n F, v.val ∈ U n p →
      ∀ S ∈ bodySets n r, D.term n F S (physicalEquiv n F v) = 0 := by
  filter_upwards [D.silent hp he,D.uniform,D.whole] with F hz ha hw
  intro n v hv S hs
  obtain ⟨hl,hu⟩ := body_mem.mp hs
  by_cases h : S = Finset.univ
  · subst S
    rw [Finset.card_univ,Fintype.card_fin] at hl hu
    rw [hw n (by omega) hu v (U_statistics hp hv),hz n (by omega) hu v hv]
    exact (physicalEquiv n F).toLinearMap.map_zero
  have hlt : S.card < n+1 := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)
  let q := S.card-1
  have hq : S.card = q+1 := by unfold q; omega
  exact subset_zero hp (ha n) (by omega : 1 ≤ q) (by omega)
    (hz q (by omega) (by omega)) v hv S hq hlt

/-- Equation (C.8) simultaneously for all particle counts n+1,
at each sufficiently large actual flux F. -/
theorem inclusion (he : D.ClosedEigen hp) :
    ∀ᶠ F in atTop, ∀ n, JainA10Separation.spherePart F (U n p) ≤
      sector p (D.hamiltonian n F) (D.scalar n F) := by
  filter_upwards [D.termwise hp he] with F hz
  intro n x hx
  obtain ⟨v,rfl⟩ := (physicalEquiv n F).surjective x
  have hv := (JainA10Separation.spherePart_mem v).mp hx
  refine (sector_mem _ _ _ v).mpr ⟨?_,U_statistics hp hv⟩
  rw [hamiltonian,interaction_apply,Finset.sum_eq_zero (hz n v hv),add_zero]

end Rule
end FQHEResearch.ChargedC02
