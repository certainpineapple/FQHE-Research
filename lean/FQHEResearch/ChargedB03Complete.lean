import FQHEResearch.ChargedB03Dressed
import FQHEResearch.ChargedB03Decomposition

/-! Paper II, B.16. Three irreducible multiplets in the exact
exchange sector, with their orbital representatives. -/

namespace FQHEResearch.SingleHole
open JainA02PhysicalHilbert JainA09Invariant JainA02AngularProjector JainA02CasimirSector
open Exciton hiding Peak

variable {n p : ℕ} {g : ℕ → ℝ} {g6 : ℝ}

theorem Peak.casimir {q M J : ℕ} {x : H q M} (h : Peak J x) (v : H q M)
    (hv : v ∈ branch J x) :
    angularCasimir Finset.univ v = ((J:ℂ)*(J+2)) • v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact casimir_descendant _ _ _ (lie q M) _ _ h.high h.weight i.val
  | zero => rw [map_zero,smul_zero]
  | add u v _ _ hu hv => rw [map_add,hu,hv,smul_add]
  | smul a v _ hv => rw [map_smul,hv,smul_comm a]

structure Multiplet {q M : ℕ} (J d : ℕ) (x : H q M) : Prop where
  peak : Peak J x
  dimension : Module.finrank ℂ (branch J x) = d
  invariant : Invariant Finset.univ (branch J x)
  casimir : ∀ v ∈ branch J x, angularCasimir Finset.univ v = ((J:ℂ)*(J+2)) • v
  irreducible : ∀ V ≤ branch J x, Invariant Finset.univ V → V = ⊥ ∨ V = branch J x

theorem Peak.multiplet {q M J d : ℕ} {x : H q M} (h : Peak J x) (hd : J+1 = d) :
    Multiplet J d x :=
  ⟨h,h.dimension.trans hd,h.invariant,h.casimir,fun _ => h.irreducible⟩

/-- The ordinary vectors are the literal two-level determinants.
For the coherent excitation the third vector is the unique
representative orthogonal to the entire two-level sector. -/
structure Identified (hn : 4 ≤ n) (p : ℕ) (x y z : State n p) : Prop where
  upper : polynomial _ _ x = upperHole n p
  lower : polynomial _ _ y = lowerHole hn p
  dressed : dressedHole hn p - polynomial _ _ z ∈ ordinary p (n-1) (2*n)
  orthogonal : z ∈ (sector p (n-1) (2*n))ᗮ

theorem complete_single_hole (hn : 4 ≤ n) (hp : 1 ≤ p)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    ∃ x y z : State n p, Identified hn p x y z ∧
      Multiplet (n+1) (n+2) x ∧ Multiplet (n-1) n y ∧ Multiplet (n-3) (n-2) z ∧
      Decomposition n p g g6 x y z := by
  obtain ⟨x,hx,hx',hu⟩ := upper_hole hn hp
  obtain ⟨y,hy,hy',hl⟩ := lower_hole hn hp
  obtain ⟨z,hz,hz',ho,hd⟩ := dressed_hole hn hp
  exact ⟨x,y,z,⟨hu,hl,hd,ho⟩,hx.multiplet rfl,hy.multiplet (by omega),
    hz.multiplet (by omega),decompose hn hp hg hg6 hx hy hz hx' hy' hz' ho⟩

/-- The numerical statement with the magnetic flux written as in B.16. -/
theorem dimension (hn : 4 ≤ n) (hp : 1 ≤ p)
    (hg : ∀ j, 2 ≤ j → j ≤ 5 → 0 < g j) (hg6 : 0 < g6) :
    Module.finrank ℂ (kernel (2*n) ((2*p+1)*n-1) p g g6) = 3*n := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := complete_single_hole hn hp hg hg6
  rw [← sphere_eq (n:=n) (by omega) p]
  exact h.dimension

end FQHEResearch.SingleHole
