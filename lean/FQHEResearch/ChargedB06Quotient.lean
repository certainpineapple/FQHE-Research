import FQHEResearch.ChargedB06Complement

/-! Identify the Hilbert orthogonal remainder with the literal quotient.
The same map intertwines each infinitesimal rotation on the two sides. -/

namespace FQHEResearch.ChargedB06
open JainA02PhysicalHilbert JainA02UnitaryHighestSpan JainA09Invariant

variable {n M : ℕ} {U V : Submodule ℂ (H n M)}

noncomputable abbrev relativeSpace (U V : Submodule ℂ (H n M)) :=
  U ⧸ V.comap U.subtype

noncomputable def classMap (U V : Submodule ℂ (H n M)) :
    (U ⊓ Vᗮ : Submodule ℂ (H n M)) →ₗ[ℂ] relativeSpace U V :=
  (V.comap U.subtype).mkQ.comp (Submodule.inclusion inf_le_left)

theorem classMap_bijective (hv : V ≤ U) : Function.Bijective (classMap U V) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [classMap,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
    have he : x.val ∈ V := hx
    apply Subtype.ext
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp x.prop.2 _ he)
  · intro y
    obtain ⟨x,rfl⟩ := (V.comap U.subtype).mkQ_surjective y
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp ((split_space hv).le x.prop)
    refine ⟨⟨b,hb⟩,?_⟩
    rw [classMap,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.mkQ_apply,
      Submodule.Quotient.eq]
    change b - x.val ∈ V
    rw [← he,show b - (a+b) = -a by abel]
    exact V.neg_mem ha

noncomputable def classEquiv (hv : V ≤ U) :
    (U ⊓ Vᗮ : Submodule ℂ (H n M)) ≃ₗ[ℂ] relativeSpace U V :=
  LinearEquiv.ofBijective _ (classMap_bijective hv)

noncomputable def induced {T : H n M →ₗ[ℂ] H n M} (hu : Stable T U) (hv : Stable T V) :
    relativeSpace U V →ₗ[ℂ] relativeSpace U V :=
  (V.comap U.subtype).mapQ _ (T.restrict hu) (fun x hx => hv x.val hx)

theorem intertwines {T : H n M →ₗ[ℂ] H n M} (h : V ≤ U) (hu : Stable T U)
    (hv : Stable T V) (ho : Stable T (U ⊓ Vᗮ))
    (x : (U ⊓ Vᗮ : Submodule ℂ (H n M))) :
    classEquiv h (T.restrict ho x) = induced hu hv (classEquiv h x) := rfl

theorem rotation_equiv (h : V ≤ U) (hu : Invariant Finset.univ U)
    (hv : Invariant Finset.univ V) (x : (U ⊓ Vᗮ : Submodule ℂ (H n M))) :
    let ho := hu.inf hv.orth
    classEquiv h ⟨_,ho.raise _ x.prop⟩ = induced hu.raise hv.raise (classEquiv h x) ∧
    classEquiv h ⟨_,ho.lower _ x.prop⟩ = induced hu.lower hv.lower (classEquiv h x) ∧
    classEquiv h ⟨_,ho.height _ x.prop⟩ = induced hu.height hv.height (classEquiv h x) :=
  ⟨rfl,rfl,rfl⟩

end FQHEResearch.ChargedB06
