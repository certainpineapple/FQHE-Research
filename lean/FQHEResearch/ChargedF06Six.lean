import FQHEResearch.ChargedF06Columns
import FQHEResearch.JainA06SixShell
import FQHEResearch.ChargedF03Kernel
import FQHEResearch.JainA02OriginalSinglet

/-! Paper IV, F06 at six particles. Instead of interpolation at two
centers use a second vector of the six-particle A02 space. A01 rejects
it and all five-particle slices lie in the unrestricted row space. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA02RelativeIdeal JainA02PhysicalH0 JainA02OriginalEq13 JainA02FluxBasis
open JainA05RankStability.Exterior JainA05LocalRows JainA05LocalKernel
open JainA06 JainA02FluxEigen JainA02OriginalSinglet JainA01OriginalHamiltonian

variable {k u p : ℕ}

theorem six_column (hp : 1 ≤ p) :
    ∃ f : FluxSpace 5 (flux 0 p), Before p f.val ∧
      IsHomogeneous f.val (15*p+3) ∧ f.val ∉ U 5 p := by
  obtain ⟨z,hz⟩ := six_outside_line hp
  let f := ZtoFlux 0 p z
  let g := fun _ : ℕ => (1:ℝ)
  have hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j := fun _ _ _ => one_pos
  obtain ⟨hs,hh⟩ := (physical_kernel_iff_Z 0 p g hg f).mp z.prop
  have hK := (K_physical p g hg f).mpr ⟨hs,hh⟩
  refine ⟨f,⟨hs,?_⟩,?_,?_⟩
  · intro S hS _ h5
    exact hK.2 S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS,h5⟩)
  · apply (weight_grade f).mp
    have hw : weightAt (N:=5) (flux 0 p) Finset.univ (15*p+3) = 0 := by
      rw [weightAt,Finset.card_univ,Fintype.card_fin,
        show flux 0 p = 5*p+1 by norm_num [flux]; omega]
      push_cast
      ring
    rw [hw,zero_smul]
    exact (original_zero_modes_singlet 0 p hp g hg f hs hh).2.1
  · intro h
    have hm := ManyHoles.capped_le_zeroMode hp (show f.val ∈ U 5 p ⊓ FluxSpace 5 (flux 0 p)
      from ⟨h,f.prop⟩)
    have hh' := (ManyHoles.physical_iff f g 1 hg one_pos).mp hm
    exact hz ((original_Eq31 0 p hp g 1 hg one_pos f hs).mp hh'.2)

theorem six_order (e : Split (N k) u 5) (hp : 1 ≤ p)
    (hn : (p+1)*6+2 ≤ k+3) (hd : 5*p+16 ≤ k+3) :
    IsLeast (orders p (flux k p) (projected e p)) 6 := by
  obtain ⟨f,hb,hg,hout⟩ := six_column hp
  have hf : flux 0 p ≤ flux k p := by
    have := Nat.mul_le_mul_left p (show 5 ≤ 2*(k+3)-1 by omega)
    norm_num [flux]
    omega
  have hm : f.val ∈ FluxSpace 5 (flux k p) := fun i => (f.prop i).trans hf
  refine projected_minimum (r:=4) e hp (by omega) ?_ hm hb.stats hg hout
    (proper_U hp (by decide) (by decide) hb)
  norm_num [Nat.choose]
  omega

end FQHEResearch.OrderJump
