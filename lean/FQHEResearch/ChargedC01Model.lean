import FQHEResearch.ChargedC01Two
import FQHEResearch.ChargedC01Condition

/-! C01 directly for a list of fixed linear conditions. Each local
Hamiltonian is constructed using its own physical flux and inner
product. No common threshold, body cutoff or degree cutoff is used. -/

open Filter
namespace FQHEResearch.ChargedC01
open JainA02PhysicalHilbert JainA05Eigenspace JainA05LocalRows
open JainA06 JainA10Separation ManyHoles

variable {I : Type} (c : I → Condition) {p : ℕ} (hp : 1 ≤ p)
    (hc : ∀ i, (c i).Closed hp)

/-- Common physical nullspace for any collection, including infinite lists. -/
noncomputable def nullspace (n p F : ℕ) : Submodule ℂ (H n F) :=
  common (fun i => (c i).term p F) n p

include hp hc in
theorem inclusion (n F : ℕ) : spherePart F (U n p) ≤ nullspace c n p F :=
  U_le_common _ hp fun i => (c i).admissible F (hc i)

variable [Fintype I]

/-- The physical exchange sector at energy zero. The term index and
the particle subsets are summed exactly once in the Hamiltonian. -/
noncomputable def zeroModes (n p F : ℕ) (g : I → ℝ) : Submodule ℂ (H n F) :=
  sector p (hamiltonian (fun i => (c i).term p F) g) 0

theorem zeroModes_eq (n p F : ℕ) (g : I → ℝ) (hg : ∀ i, 0 < g i) :
    zeroModes c n p F g = nullspace c n p F :=
  (common_eq_sector _ g hg).symm

include hp hc

theorem many_holes (s h : ℕ) (g : I → ℝ) (hg : ∀ i, 0 < g i) :
    distinctCount s h ≤ Module.finrank ℂ (zeroModes c (q s h) p (flux s h p) g) :=
  positive_bound hp h s (fun i => (c i).term p _) (fun i => (c i).admissible _ (hc i)) g hg

theorem two_holes (n : ℕ) (hn : 4 ≤ n) (g : I → ℝ) (hg : ∀ i, 0 < g i) :
    (9*n^2-11*n+8)/2 ≤ Module.finrank ℂ
      (zeroModes c (2*n-1) p (p*(2*n-1)+n-1) g) :=
  two_positive hp hn (fun i => (c i).term p _) (fun i => (c i).admissible _ (hc i)) g hg

theorem fixed_holes (h : ℕ) (g : ℕ → I → ℝ) (hg : ∀ F i, 0 < g F i) :
    ENNReal.ofReal ((3/2:ℝ)^h) ≤ liminf (fun s => ENNReal.ofReal
      ((Module.finrank ℂ (zeroModes c (q s h) p (flux s h p) (g (flux s h p))) : ℝ) /
        Module.finrank ℂ (CF s h p))) atTop :=
  liminf_bound hp h (fun s =>
    Module.finrank ℂ (zeroModes c (q s h) p (flux s h p) (g (flux s h p))))
    (Eventually.of_forall fun s => many_holes c hp hc s h _ (hg _))

end FQHEResearch.ChargedC01
