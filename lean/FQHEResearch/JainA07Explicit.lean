import FQHEResearch.JainA07DerivativeIntegral
import FQHEResearch.JainA07Six

/-! The general p contact prescription with the explicit six-body
differential. The only restrictions on the input states are the LLL
flux cap and the prescribed exchange statistics. -/

namespace FQHEResearch.JainA07
open JainA01LocalRieszDirection JainA01LocalStatistics JainA01PhysicalPermutations
open JainA02RelativeIdeal JainA02FluxBasis JainA02PhysicalHilbert JainA06 JainA08Occupation

variable {N M p : ℕ}

theorem slice_exchange {J : Type*} [Fintype J] (e : Fin (N+1) ≃ Fin 6 ⊕ J)
    {f : FluxSpace N M} (hf : Statistics p f.val) (v : J → Fin (M+1)) :
    sliceH e v (physicalEquiv N M f) ∈ exchangeSpace p M := by
  rw [sliceH_apply,exchange_mem]
  intro σ
  rw [permH,transport_apply,slice_parity e v f hf,map_smul]

theorem six_subset (hp : 1 ≤ p) (S : Finset (Fin (N+1)))
    {f g : FluxSpace N M} (hf : Statistics p f.val) (hg : Statistics p g.val)
    {x : ℝ} (hx : 0 ≤ x) (ht : x < 1) (t : ℝ) :
    derivativeSubset (sixDirection p M) (sixD p M) S
      (physicalEquiv N M f) (physicalEquiv N M g) (coord x t) =
    subsetForm (sixDirection p M) S (physicalEquiv N M f) (physicalEquiv N M g) x t := by
  by_cases h : S.card = 5+1
  · rw [derivativeSubset,subsetForm,dif_pos h,dif_pos h]
    exact (six_readout hp M).contact _ (slice_exchange _ hf) (slice_exchange _ hg) hx ht t
  · simp [derivativeSubset,subsetForm,h]

noncomputable def explicitD (hp : 1 ≤ p) (M : ℕ) :
    (i : Index p) → P ((reduced hp M i).k) → Polynomial ℂ
  | .inr ⟨3,_⟩ => sixD p M
  | i => differential (reduced hp M i).dir

theorem explicit_subset (hp : 1 ≤ p) (i : Index p) (S : Finset (Fin (N+1)))
    {f g : FluxSpace N M} (hf : Statistics p f.val) (hg : Statistics p g.val)
    {x : ℝ} (hx : 0 ≤ x) (ht : x < 1) (t : ℝ) :
    derivativeSubset (reduced hp M i).dir (explicitD hp M i) S
      (physicalEquiv N M f) (physicalEquiv N M g) (coord x t) =
    subsetForm (reduced hp M i).dir S (physicalEquiv N M f) (physicalEquiv N M g) x t := by
  rcases i with i|i
  · exact differential_subset _ _ _ _ hx ht t
  fin_cases i
  · exact differential_subset _ _ _ _ hx ht t
  · exact differential_subset _ _ _ _ hx ht t
  · exact differential_subset _ _ _ _ hx ht t
  · exact six_subset hp S hf hg hx ht t

noncomputable def explicitDensity (hp : 1 ≤ p) (V : Index p → ℝ)
    (f g : H N M) (w : ℂ) : ℂ :=
  ∑ a : Index p × Finset (Fin (N+1)), (V a.1 : ℂ) *
    derivativeSubset (reduced hp M a.1).dir (explicitD hp M a.1) a.2 f g w

theorem explicit_integral (hp : 1 ≤ p) (V : Index p → ℝ)
    {f g : FluxSpace N M} (hf : Statistics p f.val) (hg : Statistics p g.val) :
    sphere (fun x t => explicitDensity hp V
      (physicalEquiv N M f) (physicalEquiv N M g) (coord x t)) =
    @inner ℂ _ _ (physicalEquiv N M f) (hamiltonian (reduced hp M) V (physicalEquiv N M g)) := by
  rw [← hamiltonian_resolution]
  apply sphere_congr
  intro x hx ht t
  unfold explicitDensity density
  apply Finset.sum_congr rfl
  intro a _
  rw [explicit_subset hp _ _ hf hg hx ht]

end FQHEResearch.JainA07