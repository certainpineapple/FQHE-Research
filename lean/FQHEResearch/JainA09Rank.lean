import FQHEResearch.JainA09Threshold

/-! Paper I, §28. Count the common pair of threshold peaks,
including the effect of the one-orbital cap at closure. -/

open MvPolynomial
namespace FQHEResearch.JainA09Rank
open FQHEResearch Module
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert JainA02OriginalEq13
open JainA01OriginalHamiltonian JainA01LocalRieszDirection
open JainA09Descendants JainA09Kernels JainA09Threshold JainA09Allowed
open JainA09Coefficients JainA09Rows JainA09First
open JainA03PhysicalCusp JainA08RootValue JainA05Eigenspace

variable {n M p : ℕ}

theorem physical_rank (U : Submodule ℂ (H n M)) :
    finrank ℂ U = finrank ℂ (U.map (polynomial n M)) := by
  have hi : Function.Injective ((polynomial n M).comp U.subtype) :=
    (Subtype.val_injective.comp (physicalEquiv n M).symm.injective).comp Subtype.val_injective
  have h := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp,Submodule.range_subtype] at h
  exact h.symm

theorem rank_transfer (U : Submodule ℂ (H n M)) (V : Submodule ℂ (P n))
    (h : ∀ f : FluxSpace n M, physicalEquiv _ _ f ∈ U ↔ f.val ∈ V) :
    finrank ℂ U = finrank ℂ (V ⊓ FluxSpace n M : Submodule ℂ (P n)) := by
  have he : U.map (polynomial n M) = V ⊓ FluxSpace n M := by
    ext f
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨g,rfl⟩ := (physicalEquiv n M).surjective x
      rw [polynomial_apply]
      exact ⟨(h _).mp hx,g.prop⟩
    · intro hf
      let g : FluxSpace n M := ⟨f,hf.2⟩
      exact ⟨_,(h g).mpr hf.1,polynomial_apply g⟩
  rw [physical_rank,he]

theorem native_ne (hp : 1 ≤ p) : physicalNative 0 p ≠ 0 := by
  intro h
  have hc := hatState_root 0 p (p-1) hp
  rw [hat_eq_native _ _ hp,h,smul_zero,coeff_zero] at hc
  exact pow_ne_zero _ (parameter_ne _) hc.symm

theorem native_cap (hp : 1 ≤ p) : physicalNative 0 p ∈ FluxSpace 5 (5*p+1) := by
  have h := (native_mem 0 p hp).fluxDegree
  have he : flux 0 p = 5*p+1 := by unfold flux; norm_num; omega
  rw [← he]
  exact h

theorem two (hp : 1 ≤ p) : finrank ℂ (L6 p) = 2 := by
  obtain ⟨v,hv,hn,he⟩ := two_directions hp
  let u : P 5 := physicalNative 0 p
  have hu : u ≠ 0 := native_ne hp
  have hne : v ≠ 0 := by intro h; rw [h,coeff_zero] at hn; exact hn rfl
  have hc : v ∉ FluxSpace 5 (5*p+1) := by
    intro h
    have hd := (monomial_le_degreeOf 5 (mem_support_iff.mpr hn)).trans (h 5)
    change 5*p+2 ≤ 5*p+1 at hd
    omega
  have hd : (Submodule.span ℂ {u}) ⊓ (Submodule.span ℂ {v}) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx.1
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hx.2
    by_cases hz : b = 0
    · rw [← hb,hz,zero_smul]
      exact Submodule.zero_mem _
    exfalso
    apply hc
    have hh : b • v ∈ FluxSpace 5 (5*p+1) := by
      rw [hb,← ha]
      exact Submodule.smul_mem _ _ (native_cap hp)
    simpa [inv_smul_smul₀ hz] using Submodule.smul_mem _ b⁻¹ hh
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℂ {u})
    (Submodule.span ℂ {v})
  rw [hd,finrank_bot,add_zero,finrank_span_singleton hu,finrank_span_singleton hne,
    ← Submodule.span_union,Set.singleton_union] at h
  rw [he]
  exact h

variable (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6)
include hg hg6

theorem threshold_rank (hp : 1 ≤ p) (hm : 5*p+2 ≤ M) :
    finrank ℂ (highest Finset.univ (fullKernel p M g g6) (sixCut p)) = 2 := by
  have he : L6 p ≤ FluxSpace 5 M := fun _ h i => (profile_cap (six_profile hp h) i).trans hm
  rw [rank_transfer _ _ (threshold_iff g g6 hg hg6 hp),inf_eq_left.mpr he,two hp]

end FQHEResearch.JainA09Rank
