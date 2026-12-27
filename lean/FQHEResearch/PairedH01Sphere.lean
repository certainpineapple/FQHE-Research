import FQHEResearch.PairedH01Binding

open scoped BigOperators
namespace FQHEResearch.PairedH01
open MvPolynomial
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainActualPartial
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01PhysicalPermutations

/-- Kernel in the prescribed statistics sector, in the spherical
Hilbert space with all flux orbitals retained. -/
noncomputable def sphereKernel (k p : ℕ) (t : Parameter) (g : ℕ → ℝ) (g6 : ℝ) :
    Submodule ℂ (H (N k) (flux k p)) :=
  (⨅ σ : Equiv.Perm (Fin (N k+1)), LinearMap.ker
    (permH σ - (((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)) • LinearMap.id)) ⊓
  LinearMap.ker (hamiltonian p t g g6)

theorem sphere_iff (k p : ℕ) (t : Parameter) (g : ℕ → ℝ) (g6 : ℝ)
    (f : FluxSpace (N k) (flux k p)) :
    physicalEquiv _ _ f ∈ sphereKernel k p t g g6 ↔
      (∀ σ : Equiv.Perm (Fin (N k+1)), rename σ f.val =
        (((Equiv.Perm.sign σ : ℤ) : P (N k))^(p-1))*f.val) ∧
      hamiltonian p t g g6 (physicalEquiv _ _ f) = 0 := by
  simp only [sphereKernel, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero,
    permH, transport_apply, ← map_smul, (physicalEquiv _ _).injective.eq_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h σ
    have he := congrArg Subtype.val (h σ)
    rw [permFlux_val] at he
    change rename σ f.val = (((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)) • f.val at he
    rw [he, Algebra.smul_def]
    change C _ * f.val = _
    rw [map_pow, map_intCast]
  · exact fun h σ => permFlux_of_parity f h σ

/-- Identify the physical kernel with the image of the full set
of spectator tests on W. No six-body condition enters the definition of W. -/
theorem sphere_eq_map (k p : ℕ) (hp : 0 < p) (t : Parameter) (g : ℕ → ℝ) (g6 : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    sphereKernel k p t g g6 = (kernel k p t).map (physical k p hp) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f,rfl⟩ := (physicalEquiv _ _).surjective x
    obtain ⟨hpar,hH⟩ := (sphere_iff _ _ _ _ _ f).mp hx
    have h0 := ((hamiltonian_zero p t g g6 hg hg6 _).mp hH).1
    let w : W k p := ⟨(particleComplexEquiv (k+2)).symm f.val,
      ((original_Eq13 k p hp g hg).2 f).mpr ⟨hpar,h0⟩⟩
    have he : toFlux k p hp w = f :=
      Subtype.ext ((particleComplexEquiv (k+2)).apply_symm_apply f.val)
    have hx' : physical k p hp w = physicalEquiv _ _ f := congrArg (physicalEquiv _ _) he
    exact ⟨w, (physical_iff k p hp t g g6 hg hg6 w).mp (by rw [hx']; exact hH), hx'⟩
  · rintro x ⟨w,hw,rfl⟩
    apply (sphere_iff k p t g g6 (toFlux k p hp w)).mpr
    have hZ : (toFlux k p hp w).val ∈ Z k p := W_le_Zpair k p hp w.prop
    exact ⟨hZ.parity, (physical_iff k p hp t g g6 hg hg6 w).mpr hw⟩

theorem sphere_dimension (k p : ℕ) (hp : 0 < p) (t : Parameter) (g : ℕ → ℝ) (g6 : ℝ)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    Module.finrank ℂ (sphereKernel k p t g g6) = Module.finrank ℂ (kernel k p t) := by
  rw [sphere_eq_map k p hp t g g6 hg hg6]
  exact (Submodule.equivMapOfInjective _ (physical_injective k p hp) (kernel k p t)).finrank_eq.symm

end FQHEResearch.PairedH01
