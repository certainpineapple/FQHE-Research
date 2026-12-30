import FQHEResearch.ChargedC02Rule
import FQHEResearch.ChargedC01Kernel
import FQHEResearch.ChargedF03Rows

/-! C02. Transfer to the charged sectors. The scalar energy is
evaluated separately at each particle count and flux. -/

open Filter
namespace FQHEResearch.ChargedC02
open JainA02FluxBasis JainA05Eigenspace ManyHoles

variable {s h p r T : ℕ}

theorem holes_cofinal (p h : ℕ) : Tendsto (fun s => flux s h p) atTop atTop := by
  apply tendsto_atTop.2
  intro a
  filter_upwards [eventually_ge_atTop a] with s hs
  unfold flux mu
  omega

theorem ordinary_le (s h : ℕ) (hp : 1 ≤ p) : cfCount s h ≤ Module.finrank ℂ (W s h p) := by
  letI : FiniteDimensional ℂ (FluxSpace (q s h) (flux s h p)) :=
    (fluxCoeffEquiv (q s h) (flux s h p)).symm.finiteDimensional
  have hw : W s h p ≤ FluxSpace (q s h) (flux s h p) := inf_le_right
  letI : FiniteDimensional ℂ (W s h p) :=
    FiniteDimensional.of_injective _ (Submodule.inclusion_injective hw)
  rw [← CF_finrank s h p hp]
  exact Submodule.finrank_mono (CF_le_W s h p)

namespace Rule
variable (D : Rule p r T) (hp : 1 ≤ p)

noncomputable def multiplicity (n F : ℕ) :=
  Module.finrank ℂ (sector p (D.hamiltonian n F) (D.scalar n F))

theorem hole_bound (he : D.ClosedEigen hp) (h : ℕ) :
    ∀ᶠ s in atTop, Module.finrank ℂ (W s h p) ≤ D.multiplicity (q s h) (flux s h p) := by
  filter_upwards [(holes_cofinal p h).eventually (D.inclusion hp he)] with s hs
  exact ChargedC01.capped_finrank_le (hs (q s h))

theorem two_level_bound (he : D.ClosedEigen hp) (h : ℕ) :
    ∀ᶠ s in atTop, (N s h + h).choose h ≤ D.multiplicity (q s h) (flux s h p) :=
  (D.hole_bound hp he h).mono fun s h' => le_trans (ordinary_le s h hp) h'

theorem one_hole_space (he : D.ClosedEigen hp) :
    ∀ᶠ n in atTop, Module.finrank ℂ (W (n-2) 1 p) ≤ D.multiplicity (2*n) ((2*p+1)*n-1) := by
  have ht : Tendsto (fun n : ℕ => n-2) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a+2)] with n hn
    omega
  filter_upwards [ht.eventually (D.hole_bound hp he 1),eventually_ge_atTop 2] with n h hn
  have hq : q (n-2) 1 = 2*n := by unfold q; omega
  have hf : flux (n-2) 1 p = (2*p+1)*n-1 := by
    rw [flux,hq,mu,add_mul,one_mul,← mul_assoc p 2,mul_comm p 2]
    omega
  exact le_trans h (le_of_eq (congrArg₂ D.multiplicity hq hf))

theorem two_hole_space (he : D.ClosedEigen hp) :
    ∀ᶠ n in atTop, Module.finrank ℂ (W (n-3) 2 p) ≤
      D.multiplicity (2*n-1) (p*(2*n-1)+n-1) := by
  have ht : Tendsto (fun n : ℕ => n-3) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a+3)] with n hn
    omega
  filter_upwards [ht.eventually (D.hole_bound hp he 2),eventually_ge_atTop 3] with n h hn
  have hq : q (n-3) 2 = 2*n-1 := by unfold q; omega
  have hf : flux (n-3) 2 p = p*(2*n-1)+n-1 := by rw [flux,hq,mu]; omega
  exact le_trans h (le_of_eq (congrArg₂ D.multiplicity hq hf))

end Rule
end FQHEResearch.ChargedC02
