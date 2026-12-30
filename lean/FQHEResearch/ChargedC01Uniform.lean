import FQHEResearch.ChargedC01Restriction
import FQHEResearch.JainA05LocalRelabel

/-! The signed version of the last step of (C.8): the matrices
act only on their input columns in U. The scalar is arbitrary. -/

namespace FQHEResearch.ChargedC01
open JainA02FluxBasis JainA02PhysicalHilbert JainA05LocalRows JainA05Alternant
open JainA05BodySum JainA05Detector JainA05Uniform JainA10Separation

variable {n F p r T : ℕ} {B : Terms n F} {A : Blocks F}

theorem uniform_on_U (hp : 1 ≤ p) (hr : r ≤ n) (h : Uniform p r T B A)
    (hh : ∀ k, 1 ≤ k → k+1 ≤ r → ∀ m ≤ T, ∀ v : FluxSpace k F,
      v.val ∈ U k p → Channel m v → A k v = 0)
    (f : FluxSpace n F) (hf : f.val ∈ U n p) :
    ∀ S ∈ bodySets n r, B S (physicalEquiv _ _ f) = 0 := by
  intro S hs
  rw [body_mem] at hs
  let k := S.card - 1
  have he : S.card = k+1 := by unfold k; omega
  have hk : 1 ≤ k := by omega
  have hu : k+1 ≤ r := by omega
  obtain ⟨u,e,hS⟩ := JainA05LocalRelabel.inside_exists S he (by omega)
  rw [← hS]
  apply wave_injective n F
  apply coefficient_ext e
  intro d
  rw [h.local_action e hk hu f (U_statistics hp hf),map_zero,map_zero,
    spectator_zero e hp (h.rotational k hk hu) (h.cutoff k hk hu) (hh k hk hu) f hf d]
  rfl

theorem uniform_eigen (hp : 1 ≤ p) (hr : r ≤ n) (h : Uniform p r T B A)
    (hh : ∀ k, 1 ≤ k → k+1 ≤ r → ∀ m ≤ T, ∀ v : FluxSpace k F,
      v.val ∈ U k p → Channel m v → A k v = 0)
    (b : ℂ) (f : FluxSpace n F) (hf : f.val ∈ U n p) :
    interaction r b B (physicalEquiv _ _ f) = b • physicalEquiv _ _ f := by
  rw [interaction_apply,Finset.sum_eq_zero (uniform_on_U hp hr h hh f hf),add_zero]

end FQHEResearch.ChargedC01
