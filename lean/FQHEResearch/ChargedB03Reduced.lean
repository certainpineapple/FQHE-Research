import FQHEResearch.ChargedB03Complete
import FQHEResearch.JainA06Reduced

/-! B.16 for the shorter Hamiltonian of paper I. No relation is
needed between the two lists of strictly positive coefficients. -/

namespace FQHEResearch.SingleHole
open JainA02PhysicalHilbert JainA05Eigenspace JainA06

variable {N M p n : ℕ}

noncomputable def reducedKernel (N M : ℕ) (hp : 1 ≤ p) (v : Index p → ℝ) :
    Submodule ℂ (H N M) :=
  sector p (hamiltonian (reduced hp M) v) 0

theorem reduced_eq (hp : 1 ≤ p) (v : Index p → ℝ) (hv : ∀ i, 0 < v i)
    (g : ℕ → ℝ) (g6 : ℝ) (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    reducedKernel N M hp v = kernel N M p g g6 := by
  ext x
  obtain ⟨f,rfl⟩ := (physicalEquiv N M).surjective x
  rw [reducedKernel,kernel,sector_mem,sector_mem,zero_smul]
  exact and_congr_left fun hs => reduced_equal_kernel hp g g6 v hg hg6 hv f hs

theorem reduced_dimension (hn : 4 ≤ n) (hp : 1 ≤ p)
    (v : Index p → ℝ) (hv : ∀ i, 0 < v i) :
    Module.finrank ℂ (reducedKernel (2*n) ((2*p+1)*n-1) hp v) = 3*n := by
  have h : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 0 < (1:ℝ) := fun _ _ _ => one_pos
  rw [reduced_eq hp v hv (fun _ => 1) 1 h one_pos]
  exact dimension hn hp (g:=fun _ => 1) h one_pos

theorem reduced_single_hole (hn : 4 ≤ n) (hp : 1 ≤ p)
    (v : Index p → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ x y z : State n p, Identified hn p x y z ∧
      Multiplet (n+1) (n+2) x ∧ Multiplet (n-1) n y ∧ Multiplet (n-3) (n-2) z ∧
      reducedKernel (2*n) (sphere n p) hp v =
        branch (n+1) x ⊔ branch (n-1) y ⊔ branch (n-3) z := by
  have h : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 0 < (1:ℝ) := fun _ _ _ => one_pos
  obtain ⟨x,y,z,ha,hx,hy,hz,hd⟩ := complete_single_hole hn hp (g:=fun _ => 1) h one_pos
  exact ⟨x,y,z,ha,hx,hy,hz,(reduced_eq hp v hv (fun _ => 1) 1 h one_pos).trans hd.full⟩

end FQHEResearch.SingleHole
