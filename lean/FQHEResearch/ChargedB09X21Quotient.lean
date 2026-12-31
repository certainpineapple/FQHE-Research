import FQHEResearch.ChargedB09TotalAssembly
import FQHEResearch.ChargedB06Multiplets

/-! X.21 as actual Hilbert rotation representations. Quotients are
identified with invariant orthogonal complements, not arbitrary vector
space isomorphisms. All prerequisites are pending actual admission. -/
namespace FQHEResearch.ChargedB09
open Module ChargedB06 Promotion Electronic
open JainA02PhysicalHilbert JainA09Invariant
open Exciton (polynomial polynomial_injective)

noncomputable section

abbrev X21Ordinary := Shell.cf 2
def X21Depth2 := jointPhysical (shellCut 1 2)
def X21Single := jointPhysical (shellCut 1 14)
abbrev X21Full := baseKernel

theorem X21_01 : X21Ordinary ≤ X21Depth2 := by
  intro y hy
  refine ⟨Shell.cf_le (p:=2) (by decide) (fun _ _ _ => zero_lt_one) zero_lt_one hy,?_⟩
  change polynomial 7 17 y ∈ shellCut 1 2
  apply ordinary_le_shell2
  rw [← Shell.cf_image (p:=2) (by decide)]
  exact ⟨y,hy,rfl⟩

theorem X21_12 : X21Depth2 ≤ X21Single :=
  inf_le_inf_left _ (Submodule.comap_mono (shellCut_depth_mono (by decide)))

theorem X21_23 : X21Single ≤ X21Full := inf_le_left

theorem X21_inv0 : Invariant Finset.univ X21Ordinary :=
  Shell.cf_invariant (p:=2) (by decide)

theorem X21_inv1 : Invariant Finset.univ X21Depth2 :=
  shellPhysical_invariant 2 (by decide) (by decide)

theorem X21_inv2 : Invariant Finset.univ X21Single :=
  shellPhysical_invariant 14 (by decide) le_rfl

theorem X21_inv3 : Invariant Finset.univ X21Full :=
  kernel_invariant (fun _ _ _ => zero_lt_one) zero_lt_one

private theorem chart_dim (W : Submodule ℂ (Promotion.State 7)) :
    finrank ℂ (jointPhysical W) = finrank ℂ (full ⊓ W : Submodule ℂ (Promotion.State 7)) :=
  ((Submodule.equivMapOfInjective _ (polynomial_injective 7 17) (jointPhysical W)).finrank_eq).trans
    (congrArg (fun V : Submodule ℂ (Promotion.State 7) => finrank ℂ V) (jointPhysical_chart W))

theorem X21_dim0 : finrank ℂ X21Ordinary = 45 := Shell.cf_dimension (by decide)

theorem X21_dim1 : finrank ℂ X21Depth2 = 54 := by
  rw [X21Depth2,chart_dim,shellCut_eq_cut 1 2 le_rfl]
  exact depth2_dimension_exact

theorem X21_dim2 : finrank ℂ X21Single = 59 := by
  rw [X21Single,chart_dim,shellCut14_eq_unrestricted]
  exact single_dimensions_exact.2

theorem X21_dim3 : finrank ℂ X21Full = 60 :=
  eight_dimension (p:=2) (by decide) (fun _ _ _ => zero_lt_one) zero_lt_one

theorem X21_mul1 (l : ℕ) : multiplicity X21Depth2 l = finrank ℂ (jointPeak (shellCut 1 2) l) :=
  jointPeak_rank _ l

theorem X21_mul2 (l : ℕ) : multiplicity X21Single l = finrank ℂ (jointPeak (shellCut 1 14) l) :=
  jointPeak_rank _ l

theorem X21_mul2_zero : multiplicity X21Single 0 = 3 := by
  rw [X21_mul2,shellCut14_eq_unrestricted]
  exact physical_singlet_unrestricted

theorem X21_mul2_two : multiplicity X21Single 2 = 5 := by
  rw [X21_mul2]
  have hl := shellPeak_rank3_lower spinTwo two_exact spinTwo_bounded (by decide)
  rw [spin_two_ranks.2] at hl
  have hm := jointPeak_mono (shellCut_depth_mono (by decide : 3≤14)) 2
  have hu := jointPeak_full_upper (shellCut 1 14) 2 (by decide)
  rw [(eight_multiplicities 2 (by decide)).2.2.1] at hu
  exact le_antisymm hu (hl.trans hm)

theorem X21_mul3_zero : multiplicity X21Full 0 = 4 := by
  rw [show X21Full = eight 2 (fun _ => (1:ℝ)) 1 from rfl,
    eight_spin (p:=2) (by decide) (fun _ _ _ => zero_lt_one) zero_lt_one 0 (by decide)]
  exact (eight_multiplicities 2 (by decide)).2.2.2.2

/-- Orthogonal complement of ordinary in the depth-two space:
one actual irreducible ladder of each of spins 0,1,2. -/
theorem X21_first_spin : SpinSum [0,1,2] (X21Depth2 ⊓ X21Ordinaryᗮ) := by
  apply decompose_spins (b:=68) (by decide) _ (X21_inv1.inf X21_inv0.orth)
  · have h := split_dimension X21_01
    rw [X21_dim0,X21_dim1] at h
    change 45+9 = 45+finrank ℂ (X21Depth2 ⊓ X21Ordinaryᗮ : Submodule ℂ (H 7 17)) at h
    change finrank ℂ (X21Depth2 ⊓ X21Ordinaryᗮ : Submodule ℂ (H 7 17))=9
    exact (Nat.add_left_cancel h).symm
  · intro l hl
    have hle : l ≤ 2 := by simp at hl; omega
    refine ⟨by omega,?_⟩
    have h := split_spins X21_01 X21_inv0 l
    rw [X21_mul1,cf_spins (p:=2) (by decide) l (by omega)] at h
    interval_cases l
    · rw [shellPeak_depth2.1,Shell.two_level_spins.2.2.2.2] at h
      norm_num
      omega
    · rw [shellPeak_depth2.2.1,Shell.two_level_spins.2.2.2.1] at h
      norm_num
      omega
    · rw [shellPeak_depth2.2.2,Shell.two_level_spins.2.2.1] at h
      norm_num
      omega

/-- Only one spin-two ladder is added by allowing all single promotions. -/
theorem X21_second_spin : SpinSum [2] (X21Single ⊓ X21Depth2ᗮ) := by
  apply decompose_spins (b:=68) (by decide) _ (X21_inv2.inf X21_inv1.orth)
  · have h := split_dimension X21_12
    rw [X21_dim1,X21_dim2] at h
    norm_num
    omega
  · intro l hl
    have he : l=2 := by simpa using hl
    subst l
    refine ⟨by decide,?_⟩
    have h := split_spins X21_12 X21_inv1 2
    rw [X21_mul2_two,X21_mul1,shellPeak_depth2.2.2] at h
    norm_num
    omega

/-- The remaining quotient is one actual spin-zero ladder. -/
theorem X21_last_spin : SpinSum [0] (X21Full ⊓ X21Singleᗮ) := by
  apply decompose_spins (b:=68) (by decide) _ (X21_inv3.inf X21_inv2.orth)
  · have h := split_dimension X21_23
    rw [X21_dim2,X21_dim3] at h
    change 59+1 = 59+finrank ℂ (X21Full ⊓ X21Singleᗮ : Submodule ℂ (H 7 17)) at h
    change finrank ℂ (X21Full ⊓ X21Singleᗮ : Submodule ℂ (H 7 17))=1
    exact (Nat.add_left_cancel h).symm
  · intro l hl
    have he : l=0 := by simpa using hl
    subst l
    refine ⟨by decide,?_⟩
    have h := split_spins X21_23 X21_inv2 0
    rw [X21_mul3_zero,X21_mul2_zero] at h
    norm_num
    omega

/-- Each literal quotient has the exhibited SpinSum and its canonical
class equivalence intertwines all three rotation operators. -/
structure X21Quotient (U V : Submodule ℂ (H 7 17)) (ls : List ℕ) : Prop where
  inclusion : V ≤ U
  invariantU : Invariant Finset.univ U
  invariantV : Invariant Finset.univ V
  spins : SpinSum ls (U ⊓ Vᗮ)

theorem X21Quotient.rotation {U V : Submodule ℂ (H 7 17)} {ls : List ℕ}
    (h : X21Quotient U V ls) (x : (U ⊓ Vᗮ : Submodule ℂ (H 7 17))) :
    let ho := h.invariantU.inf h.invariantV.orth
    classEquiv h.inclusion ⟨_,ho.raise _ x.prop⟩ =
      induced h.invariantU.raise h.invariantV.raise (classEquiv h.inclusion x) ∧
    classEquiv h.inclusion ⟨_,ho.lower _ x.prop⟩ =
      induced h.invariantU.lower h.invariantV.lower (classEquiv h.inclusion x) ∧
    classEquiv h.inclusion ⟨_,ho.height _ x.prop⟩ =
      induced h.invariantU.height h.invariantV.height (classEquiv h.inclusion x) :=
  rotation_equiv h.inclusion h.invariantU h.invariantV x

theorem X21_ordinary_spin : SpinSum [4,4,3,2,2,2,1,0,0] X21Ordinary :=
  cf_decomposition (p:=2) (by decide)

theorem X21_quotient_spins :
    X21Quotient X21Depth2 X21Ordinary [0,1,2] ∧
    X21Quotient X21Single X21Depth2 [2] ∧
    X21Quotient X21Full X21Single [0] :=
  ⟨⟨X21_01,X21_inv1,X21_inv0,X21_first_spin⟩,
    ⟨X21_12,X21_inv2,X21_inv1,X21_second_spin⟩,
    ⟨X21_23,X21_inv3,X21_inv2,X21_last_spin⟩⟩

end
end FQHEResearch.ChargedB09
