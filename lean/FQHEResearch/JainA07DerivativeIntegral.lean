import FQHEResearch.JainA07Affine
import FQHEResearch.JainA07Hamiltonian
import FQHEResearch.JainA06Reduced

/-! Eqs. (82), (108) and (109), including the actual low-body list
of §13. This version sums over subsets, so no choice of a distinguished
cluster or exchange statistics is required. -/

namespace FQHEResearch.JainA07
open JainA02RelativeIdeal JainA02PhysicalHilbert JainA06

variable {N k M : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  (e : Fin (N+1) ≃ Fin (k+1) ⊕ J)
  (q : Direction k M) (A : P k → Polynomial ℂ)

noncomputable def derivativeContact (f g : H N M) (w : ℂ) : ℂ :=
  ∑ v, spectatorWeight v * affinePair q A (sliceH e v f) (sliceH e v g) w

theorem Readout.contact {q : Direction k M} {A : P k → Polynomial ℂ}
    {V : Submodule ℂ (H k M)} (h : Readout q A V) {f g : H N M}
    (hf : ∀ v, sliceH e v f ∈ V) (hg : ∀ v, sliceH e v g ∈ V)
    {x : ℝ} (hx : 0 ≤ x) (ht : x < 1) (t : ℝ) :
    derivativeContact e q A f g (coord x t) = JainA07.contact e q f g x t := by
  unfold derivativeContact JainA07.contact
  apply Finset.sum_congr rfl
  intro v _
  rw [h.pair (hf v) (hg v) hx ht]

noncomputable def derivativeSubset (S : Finset (Fin (N+1))) (f g : H N M) (w : ℂ) : ℂ :=
  if h : S.card = k+1 then derivativeContact (frame S h) q A f g w else 0

theorem differential_subset (S : Finset (Fin (N+1))) (f g : H N M)
    {x : ℝ} (hx : 0 ≤ x) (ht : x < 1) (t : ℝ) :
    derivativeSubset q (differential q) S f g (coord x t) = subsetForm q S f g x t := by
  by_cases h : S.card = k+1
  · rw [derivativeSubset,subsetForm,dif_pos h,dif_pos h]
    exact (differential_readout q).contact _ (fun _ => Submodule.mem_top)
      (fun _ => Submodule.mem_top) hx ht t
  · simp [derivativeSubset,subsetForm,h]

variable {I : Type} [Fintype I] (L : I → Term M) (V : I → ℝ)

noncomputable def derivativeDensity (f g : H N M) (w : ℂ) : ℂ :=
  ∑ a : I × Finset (Fin (N+1)), (V a.1 : ℂ) *
    derivativeSubset (L a.1).dir (differential (L a.1).dir) a.2 f g w

theorem derivative_integral (f g : H N M) :
    sphere (fun x t => derivativeDensity L V f g (coord x t)) =
      @inner ℂ _ _ f (hamiltonian L V g) := by
  rw [← hamiltonian_resolution]
  apply sphere_congr
  intro x hx ht t
  unfold derivativeDensity density
  apply Finset.sum_congr rfl
  intro a _
  rw [differential_subset _ _ _ _ hx ht]

theorem reduced_integral {p : ℕ} (hp : 1 ≤ p) (g : Index p → ℝ) (f h : H N M) :
    sphere (fun x t => derivativeDensity (reduced hp M) g f h (coord x t)) =
      @inner ℂ _ _ f (hamiltonian (reduced hp M) g h) :=
  derivative_integral _ _ _ _

end FQHEResearch.JainA07