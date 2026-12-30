import FQHEResearch.JainA09Grade
import FQHEResearch.JainA09Comparison
import FQHEResearch.JainA05LocalOrders

/-! Paper I, §27. The first homogeneous piece of the clustering
ideal is automatically translation invariant. -/

open MvPolynomial
namespace FQHEResearch.JainA09First
open FQHEResearch
open JainA09Grade JainA09Rows JainA09Profile JainA09Internal JainA09SixLocal
open JainA09Rule JainA09Pole JainA05LocalKernel JainA05LocalOrders
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert JainA02PhysicalH0
open JainA02PhysicalRelative JainA01HighestProjection JainA01LocalRieszDirection

variable {k p t M : ℕ}

theorem kernel_internal (f : FluxSpace k M) (h : f.val ∈ K k p) :
    physicalEquiv _ _ f ∈ internal Finset.univ p := by
  rw [internal_mem]
  intro S hS _ o ho
  rw [relativeH_mem]
  exact h.2 S hS o ho

theorem first_piece {f : P k} (hf : f ∈ K k p) (hh : IsHomogeneous f t)
    (h : ∀ u : FluxSpace k t, u.val ∈ K k p →
      physicalEquiv _ _ u ∈ highRelativeSpan Finset.univ t) :
    f ∈ profile k p t := by
  let u : FluxSpace k t := ⟨f,fun i => (degreeOf_le_totalDegree f i).trans hh.totalDegree_le⟩
  change u.val ∈ profile k p t
  rw [profile_mem]
  refine ⟨?_,hf.1,kernel_internal u hf⟩
  have hm := pole_on_high Finset.univ t (h u hf)
  rw [Submodule.mem_comap,pole_weight u ((JainA06.weight_grade u).mpr hh),if_pos rfl] at hm
  exact hm

theorem four_allowed (hp : 1 ≤ p) : L4 p = allowedFour p := by
  rw [four_kernel hp]
  refine le_antisymm ?_ (fun _ hf => ⟨hf.2,hf.1.1⟩)
  intro f hf
  apply first_piece hf.1 hf.2
  intro u hu
  have ho := Finset.mem_univ (0 : Fin 4)
  rw [← relative_equals_highest_sectors _ _ ho,relativeH_mem]
  have ha : Finset.univ ∈ activeClusters 3 := by simp [activeClusters]
  have hz := hu.2 _ ha 0 ho
  rw [show (Finset.univ : Finset (Fin (3+1))).card = 4 by decide] at hz
  exact hz

theorem six_first (hp : 1 ≤ p) {f : P 5} (hf : f ∈ K 5 p)
    (hh : IsHomogeneous f (sixCut p)) : f ∈ profile 5 p (sixCut p) := by
  apply first_piece hf hh
  intro u hu
  exact internal_high hp ⟨(exchange_iff p u).mpr hu.1,kernel_internal u hu⟩

theorem six_profile (hp : 1 ≤ p) : L6 p ≤ profile 5 p (sixCut p) := by
  rw [six_rows hp]
  exact fun _ hf => six_first hp (U_le_K _ _ hp hf.1) hf.2

theorem profile_cap {f : P 5} (hf : f ∈ profile 5 p (sixCut p)) :
    f ∈ FluxSpace 5 (5*p+2) := by
  let u : FluxSpace 5 (sixCut p) := ⟨f,profile_bound _ _ _ hf⟩
  have h := (profile_mem u p (sixCut p)).mp hf
  have hz := ((peak_flux u _ _).mp h.1).2
  intro i
  exact (local_bound u h.2.2 hz i).trans (by unfold sixCut; omega)

end FQHEResearch.JainA09First
