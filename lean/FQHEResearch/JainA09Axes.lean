import FQHEResearch.JainA09Invariant
import FQHEResearch.JainA09Flows

/-! Paper I, §26. Two ordinary unitary rotations generate the
angular action. The axes use twice iJx and twice iJy. -/

namespace FQHEResearch.JainA09Axes
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA09Invariant
open FQHEResearch.JainA09Flows

variable {N M : ℕ} (S : Finset (Fin (N+1)))

noncomputable def up : H N M →L[ℂ] H N M :=
  (transport (raiseFlux S)).toContinuousLinearMap

noncomputable def down : H N M →L[ℂ] H N M :=
  (transport (lowerFlux S)).toContinuousLinearMap

theorem up_star : star (up (M:=M) S) = down S := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  exact (transport_lower_adjoint S y x).symm

noncomputable def axes (M : ℕ) : Set (H N M →L[ℂ] H N M) :=
  {up S - down S, Complex.I • (up S + down S)}

theorem axes_skew (A : H N M →L[ℂ] H N M) (ha : A ∈ axes S M) : star A = -A := by
  have hd : star (down (M:=M) S) = up S := by rw [← up_star,star_star]
  rcases ha with rfl | ha
  · rw [ContinuousLinearMap.star_eq_adjoint,map_sub,← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint,up_star,hd,neg_sub]
  · rw [Set.mem_singleton_iff] at ha
    rw [ha,star_smul,ContinuousLinearMap.star_eq_adjoint,map_add,
      ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.star_eq_adjoint,
      up_star,hd,Complex.star_def,Complex.conj_I]
    apply ContinuousLinearMap.ext
    intro x
    change -Complex.I • (down S x + up S x) = -(Complex.I • (up S x + down S x))
    rw [neg_smul,add_comm]

theorem axes_iff (U : Submodule ℂ (H N M)) :
    (∀ A ∈ axes S M, Preserves U A) ↔ Invariant S U := by
  constructor
  · intro h
    have hr (x) (hx : x ∈ U) : up S x ∈ U ∧ down S x ∈ U := by
      have hm : up S x - down S x ∈ U := h _ (Set.mem_insert _ _) x hx
      have hp : Complex.I • (up S x + down S x) ∈ U :=
        h _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) x hx
      have ha : up S x + down S x ∈ U := by
        simpa only [smul_smul,inv_mul_cancel₀ Complex.I_ne_zero,one_smul] using
          U.smul_mem Complex.I⁻¹ hp
      have hu : up S x ∈ U := by
        have ht := U.smul_mem ((2:ℂ)⁻¹) (U.add_mem ha hm)
        rw [show up S x + down S x + (up S x - down S x) = (2:ℂ) • up S x by
          rw [two_smul]; abel,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul] at ht
        exact ht
      exact ⟨hu,by simpa using U.sub_mem ha hu⟩
    refine ⟨fun x hx => (hr x hx).1,fun x hx => (hr x hx).2,?_⟩
    intro x hx
    rw [← (transport_lie _ _ _ (actual_flux_lie S)).RL x]
    exact U.sub_mem (hr _ (hr x hx).2).1 (hr _ (hr x hx).1).2
  · intro h A ha x hx
    rcases ha with rfl | ha
    · exact U.sub_mem (h.raise x hx) (h.lower x hx)
    · rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact U.smul_mem Complex.I (U.add_mem (h.raise x hx) (h.lower x hx))

end FQHEResearch.JainA09Axes
