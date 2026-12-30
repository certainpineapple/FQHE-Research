import FQHEResearch.PairedH01Identification

open scoped BigOperators
namespace FQHEResearch.PairedH04
open MvPolynomial
open FQHEResearch.PairedH01
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02OriginalEq13
open FQHEResearch.JainA02ActualCurve
open FQHEResearch.JainA01LocalStatistics
open FQHEResearch.JainA01PhysicalPermutations
open FQHEResearch.JainActualPartial
open FQHEResearch.JainA02GlobalRaise

open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02SingletRelative

variable {n M : ℕ}

/-- Coordinates around a common complex center. Spectators use
the same translated chart, with every monomial coefficient tested. -/
noncomputable def translate (z : ℂ) : P n →+* P n :=
  eval₂Hom C (fun i => X i + C z)

theorem translate_smul (z a : ℂ) (f : P n) :
    translate z (a • f) = a • translate z f := by
  rw [Algebra.smul_def,Algebra.smul_def]
  change translate z (C a * f) = C a * translate z f
  simp [translate]

theorem translate_zero (f : P n) : translate 0 f = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [translate]
  | add f g hf hg => rw [map_add,hf,hg]
  | mul_X f i hf => rw [map_mul,hf]; simp [translate]

theorem translate_singlet (f : P n) (hf : globalRaise f = 0) (z : ℂ) :
    translate z f = f := by
  let o : Fin (n+1) := 0
  let D : P n →+* P n := (uncenterMap Finset.univ o).comp (zeroAnchor o)
  have hd (i : Fin (n+1)) : D (X i) = X i - X o := by
    by_cases h : i = o
    · simp [D,zeroAnchor,h]
    · simp [D,zeroAnchor,h,uncenter_X]
  have he (g : P n) : translate z (D g) = D g := by
    induction g using MvPolynomial.induction_on with
    | C a => simp [D,zeroAnchor,uncenter_C,translate]
    | add f g hf hg => rw [map_add,map_add,hf,hg]
    | mul_X f i hf => rw [map_mul,map_mul,hf,hd,map_sub]; simp [translate]
  have hD : D f = f := by
    change uncenterMap _ _ (zeroAnchor o f) = _
    rw [← global_center_zeroAnchor o f hf,center_inverse]
  simpa only [hD] using he f

variable {ι : Type} (F : ι → Module.Dual ℂ (P n))

/-- For each ordered cluster, test the linear combination of Taylor
coefficients at every center in the finite chart. -/
noncomputable def atCenter (σ : Equiv.Perm (Fin (n+1))) (z : ℂ) (i : ι) :
    Module.Dual ℂ (H n M) where
  toFun x := F i (translate z (rename σ ((physicalEquiv n M).symm x).val))
  map_add' := by intro x y; simp only [map_add,Submodule.coe_add]
  map_smul' := by
    intro a x
    simp only [map_smul,Submodule.coe_smul_of_tower,translate_smul,RingHom.id_apply]

noncomputable def passAt (M : ℕ) (σ : Equiv.Perm (Fin (n+1))) : Submodule ℂ (H n M) :=
  ⨅ z : ℂ, ⨅ i : ι, LinearMap.ker (atCenter F σ z i)

theorem pass_iff {p : ℕ} (f : FluxSpace n M) (hr : globalRaise f.val = 0)
    (hpar : ∀ σ : Equiv.Perm (Fin (n+1)), rename σ f.val =
      (((Equiv.Perm.sign σ : ℤ) : P n)^(p-1))*f.val) :
    (∀ σ, physicalEquiv n M f ∈ passAt F M σ) ↔ ∀ i, F i f.val = 0 := by
  simp only [passAt,Submodule.mem_iInf,LinearMap.mem_ker,atCenter,
    LinearMap.coe_mk,AddHom.coe_mk,LinearEquiv.symm_apply_apply]
  constructor
  · intro h i
    simpa [translate_zero] using h (Equiv.refl _) 0 i
  · intro h σ z i
    have he := congrArg Subtype.val (permFlux_of_parity f hpar σ)
    rw [permFlux_val] at he
    change rename σ f.val = (((Equiv.Perm.sign σ : ℤ) : ℂ)^(p-1)) • f.val at he
    rw [he,translate_smul,translate_singlet _ hr,map_smul,h i,smul_zero]

end FQHEResearch.PairedH04
