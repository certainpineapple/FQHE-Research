import FQHEResearch.JainK01Commutators
import FQHEResearch.JainK01Local
import FQHEResearch.JainK01Singlet

/-! Paper II, (A.2). The untruncated determinant span is stable
under both total ladder operators, at any output flux. -/

open Function MvPolynomial
namespace FQHEResearch.JainK01Stable
open FQHEResearch
open JainK01Tensor JainK01Rows JainK01Alternant JainK01Grade JainK01Allowed
open JainK01Local JainK01Derivative JainK01Lower JainK01LowerRows JainK01Commutators
open JainK01Singlet JainK01Translation JainA02PhysicalDelta JainA02RelativeIdeal

variable {N p : ℕ}

theorem update_mem (hp : 1 ≤ p) (a : Index N → Label) (i : Index N)
    {R : Row} (h : R ∈ rows) :
    alt N p (applyRows (update (ordinary ∘ a) i R) (Delta N ^ p)) ∈ full N p := by
  apply alt_tensor_mem hp
  intro j
  by_cases he : j = i
  · subst j; rwa [update_self]
  · rw [update_of_ne he]; exact ordinary_mem _

theorem total_mem (hp : 1 ≤ p) {f : Coeffs N} (hf : f ∈ full N p) :
    total N f ∈ full N p := by
  have he : full N p ≤ (full N p).comap (total N) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,column,slater_alt hp,total_alt,ordered_total,map_sum]
    exact Submodule.sum_mem _ fun i _ => update_mem hp a i (bracket_mem _)
  exact he hf

theorem lower_mem (hp : 1 ≤ p) (M : ℕ) {f : Coeffs N} (hf : f ∈ full N p) :
    lower N M f ∈ full N p := by
  have hz : clusterLower (p*N) Finset.univ (Delta N ^ p) = 0 :=
    congrArg Subtype.val (jastrow_singlet N p).2.2
  have he : full N p ≤ (full N p).comap (lower N M) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,column,slater_alt hp,lower_alt,lower_apply M (p*N),
      hz,map_zero,zero_add,map_sum]
    exact Submodule.sum_mem _ fun i _ => update_mem hp a i (lowerBracket_mem _ _ _)
  exact he hf

theorem raise_poly (hp : 1 ≤ p) {f : P N} (hf : coordinates N f ∈ full N p) :
    coordinates N (clusterRaise Finset.univ f) ∈ full N p := by
  rw [← JainA02GlobalRaise.globalRaise,← total_coordinates]
  exact total_mem hp hf

theorem lower_poly (hp : 1 ≤ p) (M : ℕ) {f : P N} (hf : coordinates N f ∈ full N p) :
    coordinates N (clusterLower M Finset.univ f) ∈ full N p := by
  rw [← lower_coordinates]
  exact lower_mem hp M hf

end FQHEResearch.JainK01Stable
