import FQHEResearch.JainK01Subgroup
import FQHEResearch.JainA07Jet

/-! Paper II, Appendix A3. The allowed subspace of a cluster is
stable under the full angular momentum of any one spectator. -/

open Function MvPolynomial
namespace FQHEResearch.JainK01Spectator
open FQHEResearch
open JainK01Tensor JainK01Subgroup JainK01Restriction JainK01Invariant
open JainK01Lower JainK01Derivative JainA02RelativeIdeal JainA02FluxBasis
open JainA02FluxOperators JainA02FluxEigen JainA02PhysicalHilbert
open JainA06 JainA09Tensor JainA09Invariant

variable {N k M p : ℕ} {J : Type} [Fintype J] (e : Index N ≃ Index k ⊕ J)

omit [Fintype J] in
theorem exterior_index {i : Index N} (hi : i ∉ cluster e) : ∃ j, i = outside e j := by
  obtain ⟨a,rfl⟩ := e.symm.surjective i
  cases a with
  | inl a => exact (hi (Finset.mem_map_of_mem (inside e) (Finset.mem_univ a))).elim
  | inr j => exact ⟨j,rfl⟩

omit [Fintype J] in
theorem join_update [DecidableEq J] (v : J → ℕ) (x : Exp k) (j : J) (b : ℕ) :
    update (join e x v) (outside e j) b = join e x (update v j b) := by
  funext i
  obtain ⟨i,rfl⟩ := e.symm.surjective i
  cases i with
  | inl i => simp [join,update_apply,outside]
  | inr a => simp [join,update_apply,outside]

theorem exterior_raise (j : J) {f : FluxSpace N M}
    (h : physicalEquiv _ _ f ∈ lifted e M p) :
    physicalEquiv _ _ (raiseFlux {outside e j} f) ∈ lifted e M p := by
  classical
  rw [lifted_coordinates] at h ⊢
  intro v
  have he : extract e v (coordinates N (raiseFlux {outside e j} f).val) =
      ((v j : ℂ)+1) • extract e (update v j (v j + 1)) (coordinates N f.val) := by
    funext x
    let i := outside e j
    let y := join e x v
    have hy : y i = v j := by simp [y,i,join,outside]
    have hd : exponent (join e x (update v j (v j + 1))) =
        Finsupp.single i 1 + exponent y := by
      rw [← join_update]
      ext a
      rw [Finsupp.add_apply]
      change update y i (v j+1) a = Finsupp.single i 1 a + y a
      by_cases ha : a = i
      · subst a; simp [hy,add_comm]
      · simp [ha,Finsupp.single_apply,Ne.symm ha]
    change coeff (exponent y) (clusterRaise {i} f.val) =
      ((v j : ℂ)+1) * coeff (exponent (join e x (update v j (v j+1)))) f.val
    rw [clusterRaise,vectorField,Finset.sum_singleton,pow_zero,one_mul,JainA07.partial_coeff,
      hd,show exponent y i = v j from hy]
  rw [he]
  exact Submodule.smul_mem _ _ (h _)

theorem exterior_lower (j : J) {f : FluxSpace N M}
    (h : physicalEquiv _ _ f ∈ lifted e M p) :
    physicalEquiv _ _ (lowerFlux {outside e j} f) ∈ lifted e M p := by
  classical
  rw [lifted_coordinates] at h ⊢
  intro v
  have he : extract e v (coordinates N (lowerFlux {outside e j} f).val) =
      gain M (v j) • extract e (update v j (v j - 1)) (coordinates N f.val) := by
    let i := outside e j
    change extract e v (coordinates N (clusterLower M {i} f.val)) = _
    rw [clusterLower,vectorField,Finset.sum_singleton,Finset.sum_singleton,
      ← lowerAt_coordinates]
    funext x
    change gain M (join e x v i) * coordinates N f.val (dropAt i (join e x v)) =
      gain M (v j) * coordinates N f.val (join e x (update v j (v j-1)))
    have hy : join e x v i = v j := by simp [join,i,outside]
    rw [dropAt,hy,join_update]
  rw [he]
  exact Submodule.smul_mem _ _ (h _)

end FQHEResearch.JainK01Spectator
