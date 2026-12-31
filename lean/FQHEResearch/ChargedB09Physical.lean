import FQHEResearch.ChargedB06Exact
import FQHEResearch.ChargedB08First

/-! Eight electrons at flux 17. Use the same physical exchange sector
as in B.28 and the projection-before-intersection convention of X.1. -/

namespace FQHEResearch.ChargedB09
open ManyHoles Promotion Module ChargedB06
open JainA02PhysicalHilbert JainA02FluxBasis
open Exciton (polynomial polynomial_injective polynomial_eq)

noncomputable abbrev full := Z 1 2 2

noncomputable def stage (a d : ℕ) := full ⊓ cut 2 7 3 a d

noncomputable abbrev unrestricted (a : ℕ) := Promotion.level 1 2 2 a

theorem physical_kernel {g : ℕ → ℝ} {g6 : ℝ}
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (h6 : 0 < g6) :
    (eight 2 g g6).map (polynomial 7 17) = full := by
  change (SingleHole.kernel 7 17 2 g g6).map _ = zeroMode 7 17 2
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨f,rfl⟩ := (physicalEquiv 7 17).surjective w
    rw [polynomial_eq,zeroMode_iff]
    obtain ⟨hk,hq⟩ := (SingleHole.kernel_iff hg h6 f).mp hw
    exact ⟨hk,f.prop,hq⟩
  · intro hv
    obtain ⟨hk,hf,hq⟩ := zeroMode_iff.mp hv
    let f : FluxSpace 7 17 := ⟨v,hf⟩
    exact ⟨physicalEquiv 7 17 f,(SingleHole.kernel_iff hg h6 f).mpr ⟨hk,hq⟩,polynomial_eq f⟩

theorem dimension_full : finrank ℂ full = 60 := by
  have hg : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → (0 : ℝ) < (fun _ : ℕ => (1 : ℝ)) j :=
    fun _ _ _ => zero_lt_one
  have h6 : (0 : ℝ) < 1 := zero_lt_one
  rw [← physical_kernel (g := fun _ => 1) hg h6]
  let e := Submodule.equivMapOfInjective _ (polynomial_injective 7 17)
    (eight 2 (fun _ => 1) 1)
  exact e.finrank_eq.symm.trans (eight_dimension (p := 2) (by decide) hg h6)

theorem dimension_ordinary : finrank ℂ (unrestricted 0) = 45 := by
  change increment 1 2 2 0 = 45
  rw [increment_zero 1 2 (by decide)]
  rfl

theorem stage_le (a d : ℕ) : stage a d ≤ unrestricted a :=
  inf_le_inf_left _ cut_le

theorem saturate (a d : ℕ) (hd : 14 ≤ d) : stage a d = unrestricted a := by
  rw [stage, cut_full hd]
  rfl

theorem stage_mono {a d e : ℕ} (h : d ≤ e) : stage a d ≤ stage a e :=
  inf_le_inf_left _ (cut_mono h)

theorem single_bounds : 53 ≤ finrank ℂ (unrestricted 1) ∧
    finrank ℂ (unrestricted 1) ≤ 60 := by
  have h := first_bound 1 (p:=2) (h:=2) (by decide) (by decide)
  change 8 ≤ finrank ℂ (unrestricted 1) - finrank ℂ (unrestricted 0) at h
  rw [dimension_ordinary] at h
  refine ⟨by omega, ?_⟩
  rw [← dimension_full]
  exact dimension_le 1 2 2 1

end FQHEResearch.ChargedB09
