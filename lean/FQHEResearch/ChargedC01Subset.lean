import FQHEResearch.ChargedC01Descendants
import FQHEResearch.ChargedB05Spectator

/-! The physical subset projector, with its full spectator Hilbert
space. Equal body and particle counts require no fictitious spectator. -/

open MvPolynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalAdjoint JainA02PhysicalHilbert
open JainA05LocalRows JainA05RankStability.Exterior JainA05Detector JainA05Alternant
open JainA06

variable {n u k F p : ℕ} {J : Type} [Fintype J]

theorem slice_eq_coefficient (e : Fin (n+1) ≃ Fin (k+1) ⊕ J) (b : J ≃ Fin (u+1))
    (v : J → Fin (F+1)) (f : FluxSpace n F) :
    (JainA06.slice e v f).val =
      coefficient (outsideFirst e b) (configExponent (v ∘ b.symm)) f.val := by
  let d := configExponent (v ∘ b.symm)
  let g : FluxSpace k F := ⟨_,Exciton.int_degree (outsideFirst e b) d f⟩
  suffices JainA06.slice e v f = g from congrArg Subtype.val this
  apply coeffVector_injective
  funext a
  rw [slice_coeff]
  change coeff (configExponent (mergeCfg e a v)) f.val =
    coeff (configExponent a) (coefficient (outsideFirst e b) d f.val)
  rw [Exciton.join_coeff]
  have he : Exciton.joinExp (outsideFirst e b) d (configExponent a) =
      configExponent (mergeCfg e a v) := by
    apply (split_exp _ _ _ _).mpr
    constructor
    · ext i
      change (v (b.symm i)).val = (mergeCfg e a v (e.symm (Sum.inr (b.symm i)))).val
      simp [mergeCfg]
    · ext i
      change (a i).val = (mergeCfg e a v (e.symm (Sum.inl i))).val
      simp [mergeCfg]
  rw [he]

theorem Admissible.satisfies {hp : 1 ≤ p} {q : Direction k F} (h : Admissible hp q)
    (f : FluxSpace n F) (hf : f.val ∈ U n p) : Satisfies q (physicalEquiv _ _ f) := by
  classical
  rcases lt_trichotomy n k with hn|rfl|hn
  · exact satisfies_absent q _ hn
  · exact (satisfies_self q (U_statistics hp hf)).mpr (h.pass f hf)
  intro S
  rw [subset_zero_iff]
  intro hs v
  let J := {i // i ∉ S}
  let e := frame S hs
  have hc := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hc
  let b : J ≃ Fin (n-k-1+1) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    change n+1 = k+1 + Fintype.card J at hc
    omega)
  rw [sliceH_apply]
  apply h.pass
  rw [slice_eq_coefficient e b]
  exact coefficient_U _ _ hp hf

end FQHEResearch.ChargedC01
