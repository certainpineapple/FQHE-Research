import FQHEResearch.JainK01Line
import FQHEResearch.JainK01Center
import FQHEResearch.JainK01Nonzero

/-! Appendix C. Transport the degree-72 rank bound to the physical
Hilbert space. Its invariant local span is exactly the filled shell. -/

open MvPolynomial
namespace FQHEResearch.JainK01PhysicalLine
open FQHEResearch
open JainK01Tensor JainK01Allowed JainK01Projection JainK01Shell JainK01Singlet
open JainK01Local JainK01Alternant JainK01Sphere JainK01Invariant JainK01Descent
open JainK01Line JainK01Center JainK01Small
open JainA02FluxBasis JainA02FluxOperators JainA02FluxEigen JainA02PhysicalHilbert
open JainA02PhysicalRelative JainA09Pole JainA09Invariant JainA09Rule JainA09Coefficients

noncomputable def state (s : Shell 8 3) : H 8 16 := physicalEquiv 8 16 (wave s 2)

theorem state_ne (s : Shell 8 3) : state s ≠ 0 := by
  intro he
  exact wave_three s ((physicalEquiv 8 16).injective (he.trans (map_zero _).symm))

theorem state_mem (s : Shell 8 3) : state s ∈ localSpace 8 16 2 := by
  rw [state,localSpace_mem]
  have h := physical_projected s (by decide) 2
  rw [slater_alt (by decide : 1 ≤ 2)] at h
  have hm := alt_tensor_mem (by decide : 1 ≤ 2) (shellRow (flux 3 2) ∘ s)
    (fun i => shellRow_mem _ _)
  rw [← h] at hm
  exact ((full 8 2).smul_mem_iff (pow_ne_zero 9 (scale_ne (flux 3 2)))).mp hm

theorem pole_state (s : Shell 8 3) : pole Finset.univ 72 (state s) = state s := by
  have hz : zFlux Finset.univ (wave s 2) =
      weightAt (N:=8) 16 Finset.univ 72 • wave s 2 := by
    rw [(wave_singlet s (by decide) (by decide : 1 ≤ 2)).2.1]
    norm_num [weightAt]
  exact (pole_weight (M:=16) (wave s 2) hz 72).trans (if_pos rfl)

theorem passed (f : FluxSpace 8 16) : Passed (coordinates 8 f.val) := by
  intro i
  by_contra hn
  have hd := monomial_le_degreeOf 0 (mem_support_iff.mpr
    (show coeff (exponent (point i)) f.val ≠ 0 from hn))
  exact (not_le_of_gt (over_flux i)) (le_trans hd (f.property 0))

theorem pole_line (s : Shell 8 3) {x : H 8 16} (hx : x ∈ localSpace 8 16 2) :
    pole Finset.univ 72 x ∈ ℂ ∙ state s := by
  have ht (y : H 8 16) (hy : y ∈ localSpace 8 16 2) :
      polynomial 8 16 (pole Finset.univ 72 y) ∈ D 8 2 72 :=
    pole_mem y |>.mpr (stable_pole (local_invariant (by decide : 1 ≤ 2)) _ y hy)
  have hw := ht _ (state_mem s)
  rw [pole_state,state,polynomial_apply] at hw
  have hn : coordinates 8 (wave s 2).val ≠ 0 := by
    intro he
    exact wave_three s (Subtype.ext (coordinates_inj 8 (he.trans (map_zero _).symm)))
  have hm := ht x hx
  obtain ⟨f,hf⟩ := (physicalEquiv 8 16).surjective (pole Finset.univ 72 x)
  rw [← hf,polynomial_apply] at hm
  obtain ⟨z,hz⟩ := proportional hm hw (passed f) (passed (wave s 2)) hn
  rw [← map_smul] at hz
  have he : z • wave s 2 = f := Subtype.ext (coordinates_inj 8 hz)
  exact Submodule.mem_span_singleton.mpr ⟨z,by rw [state,← map_smul,he,hf]⟩

theorem local_line (s : Shell 8 3) : localSpace 8 16 2 = ℂ ∙ state s := by
  have hs := wave_singlet s (by decide) (by decide : 1 ≤ 2)
  have hi : Invariant Finset.univ (ℂ ∙ state s) := invariant_line hs.1 hs.2.2 hs.2.1
  apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr (state_mem s))
  rw [← center (t:=72) hi (by simp) 0 (Finset.mem_univ _)]
  exact le_core (local_invariant (by decide)) (fun _ hx => pole_line s hx)

end FQHEResearch.JainK01PhysicalLine
