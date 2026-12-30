import FQHEResearch.ChargedB06Physical

/-! Exact identification of highest-weight spaces with the spaces
used in the finite certificates. The maps use physicalEquiv with
the original spherical normalization. -/

open MvPolynomial
namespace FQHEResearch.ChargedB06
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert
open JainA02PhysicalSU2 JainA02OriginalSinglet JainA02GlobalRaise
open JainA02FluxEigen JainA02FluxOperators JainA02PhysicalRelative
open JainA01OriginalHamiltonian JainA05Eigenspace JainA09Profile
open SingleHole (kernel)

variable {n f D p M : ℕ} {g : ℕ → ℝ} {g6 : ℝ}

noncomputable abbrev peaks (U : Submodule ℂ (H n M)) (d : ℕ) :=
  JainA09Descendants.highest Finset.univ U d

theorem z_euler (w : FluxSpace n M) (d : ℕ) :
    zFlux Finset.univ w = weightAt (N:=n) M Finset.univ d • w ↔
    globalEuler w.val = C (d:ℂ) * w.val := by
  erw [Subtype.ext_iff]
  change clusterTwiceZ M Finset.univ w.val = weightAt (N:=n) M Finset.univ d • w.val ↔ _
  rw [Algebra.smul_def,algebraMap_eq]
  refine ⟨angular_euler_deficit _ _ _ _, fun he => ?_⟩
  unfold globalEuler at he
  rw [clusterTwiceZ,weightAt,he,map_sub,map_mul]
  ring

theorem peak_mem (w : FluxSpace n M) (d : ℕ) (U : Submodule ℂ (H n M)) :
    physicalEquiv _ _ w ∈ peaks U d ↔
    physicalEquiv _ _ w ∈ U ∧ globalRaise w.val = 0 ∧ globalEuler w.val = C (d:ℂ)*w.val := by
  rw [peaks,JainA09Descendants.highest,Submodule.mem_inf,peak_flux,z_euler]
  exact and_congr_right fun _ => and_congr (Subtype.ext_iff) Iff.rfl

variable (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hg hg6

theorem physical_iff (hn : n = 1 ∨ n = 2) (hp : 1 ≤ p)
    (hm : 5*(p-1)+7 ≤ (p-1)*(n+5)+f) (w : FluxSpace (n+5) ((p-1)*(n+5)+f)) :
    physicalEquiv _ _ w ∈ peaks (kernel _ _ p g g6) (shift (n+5) p+D) ↔
    ∃ v ∈ residual n f D p, w.val = dress (n+5) p v := by
  rw [peak_mem,kernel,sector_mem,zero_smul,originalH_zero_iff _ _ _ hg hg6,Nat.cast_add]
  have h := H0_iff_leading (D:=D) (by omega) hp g hg w
  have hq (v) (hv : Leading f D v) (he : w.val = dress (n+5) p v) :
      (∀ S, QAt p S (physicalEquiv _ _ w) = 0) ↔ TestAll p f D v := by
    cases p with
    | zero => omega
    | succ r => exact hv.physical_test hn w he hm
  constructor
  · rintro ⟨⟨⟨hh,hQ⟩,hs⟩,hr,he⟩
    obtain ⟨v,hv,hv'⟩ := h.mp ⟨hs,hh,hr,he⟩
    exact ⟨v,(residual_iff (by omega) v).mpr ⟨hv,(hq v hv hv').mp hQ⟩,hv'⟩
  · rintro ⟨v,hv,he⟩
    obtain ⟨hl,ht⟩ := (residual_iff (by omega) v).mp hv
    obtain ⟨hs,hh,hr,hd⟩ := h.mpr ⟨v,hl,he⟩
    exact ⟨⟨⟨hh,(hq v hl he).mpr ht⟩,hs⟩,hr,hd⟩

theorem peak_dimension (hn : n = 1 ∨ n = 2) (hp : 1 ≤ p)
    (hm : 5*(p-1)+7 ≤ (p-1)*(n+5)+f) (d : ℕ) :
    Module.finrank ℂ (peaks (kernel (n+5) ((p-1)*(n+5)+f) p g g6) (shift (n+5) p+d)) =
      Module.finrank ℂ (sector (n+6) f d p) := by
  let e := physicalEquiv (n+5) ((p-1)*(n+5)+f)
  let L := (FluxSpace _ _).subtype.comp e.symm.toLinearMap
  have hi : Function.Injective L := Subtype.val_injective.comp e.symm.injective
  let U := peaks (kernel (n+5) ((p-1)*(n+5)+f) p g g6) (shift (n+5) p+d)
  let V := residual n f d p
  have he : U.map L = V.map (dress (n+5) p) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨w,rfl⟩ := e.surjective y
      obtain ⟨v,hv,h⟩ := (physical_iff hg hg6 hn hp hm w).mp hy
      refine ⟨v,hv,?_⟩
      change _ = (e.symm (e w)).val
      rw [e.symm_apply_apply,h]
    · rintro ⟨v,hv,rfl⟩
      let w := (⟨_,dress_flux (residual_flux hv) p⟩ : FluxSpace (n+5) ((p-1)*(n+5)+f))
      refine ⟨e w,(physical_iff hg hg6 hn hp hm w).mpr ⟨v,hv,rfl⟩,?_⟩
      change (e.symm (e w)).val = _
      rw [e.symm_apply_apply]
  rw [(Submodule.equivMapOfInjective L hi U).finrank_eq,he,
    ← (Submodule.equivMapOfInjective _ (dress_injective _ _) V).finrank_eq]
  exact residual_dimension (by omega)

end FQHEResearch.ChargedB06
