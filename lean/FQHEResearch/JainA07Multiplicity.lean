import FQHEResearch.JainA07Relabel
import FQHEResearch.JainA07Explicit

/-! The multiplicity of one labelled cluster is exactly the binomial
coefficient in Eq. (105). The cluster may be specified by any frame. -/

namespace FQHEResearch.JainA07
open JainA02FluxBasis JainA02PhysicalHilbert JainA08Occupation JainA06

variable {N k p M : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  (e : Fin (N+1) ≃ Fin (k+1) ⊕ J) (q : Direction k M)
  {f g : FluxSpace N M} (hf : Statistics p f.val) (hg : Statistics p g.val)

theorem subset_card (k N : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin (N+1)) => S.card = k+1)).card =
      (N+1).choose (k+1) := by
  have h : Finset.univ.filter (fun S : Finset (Fin (N+1)) => S.card = k+1) =
      Finset.univ.powersetCard (k+1) := by
    ext
    simp
  rw [h,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

include hf hg in
theorem multiply_contact (x t : ℝ) :
    ((N+1).choose (k+1):ℂ) * contact e q (physicalEquiv N M f) (physicalEquiv N M g) x t =
      ∑ S, subsetForm q S (physicalEquiv N M f) (physicalEquiv N M g) x t := by
  rw [← subset_card,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : S.card = k+1
  · rw [if_pos hs,subsetForm,dif_pos hs]
    exact contact_relabel _ _ q hf hg x t
  · rw [if_neg hs,subsetForm,dif_neg hs]

noncomputable def total (q : Direction k M) (f : H N M) : H N M :=
  ∑ S, onSubset q S f

theorem total_resolution (x y : H N M) :
    sphere (fun a t => ∑ S, subsetForm q S x y a t) = @inner ℂ _ _ x (total q y) := by
  rw [sphere_sum (fun S => subsetForm q S x y) (fun _ => regular_subset _ _ _ _)]
  simp only [subset_resolution,total,inner_sum]

include hf hg in
theorem first_group :
    sphere (fun x t => ((N+1).choose (k+1):ℂ) *
      derivativeContact e q (differential q) (physicalEquiv N M f) (physicalEquiv N M g)
        (coord x t)) =
    @inner ℂ _ _ (physicalEquiv N M f) (total q (physicalEquiv N M g)) := by
  rw [← total_resolution]
  apply sphere_congr
  intro x hx ht t
  rw [← multiply_contact e q hf hg]
  congr 1
  exact (differential_readout q).contact e (fun _ => Submodule.mem_top)
    (fun _ => Submodule.mem_top) hx ht t

include hf hg in
theorem first_six (hp : 1 ≤ p) (e₆ : Fin (N+1) ≃ Fin 6 ⊕ J) :
    sphere (fun x t => ((N+1).choose 6:ℂ) *
      derivativeContact e₆ (sixDirection p M) (sixD p M) (physicalEquiv N M f) (physicalEquiv N M g)
        (coord x t)) =
    @inner ℂ _ _ (physicalEquiv N M f) (total (sixDirection p M) (physicalEquiv N M g)) := by
  rw [← total_resolution]
  apply sphere_congr
  intro x hx ht t
  rw [← multiply_contact e₆ _ hf hg]
  exact congrArg (fun z => ((N+1).choose 6:ℂ) * z)
    ((six_readout hp M).contact e₆ (slice_exchange e₆ hf) (slice_exchange e₆ hg) hx ht t)

end FQHEResearch.JainA07