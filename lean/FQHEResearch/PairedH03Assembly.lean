import FQHEResearch.PairedH03Population
import FQHEResearch.PairedH03OrdinaryDisk

/-! The direct product of all ordinary input spaces is finite. Its
dimension is exactly the two-partition coefficient in (V.3). -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

open Module

variable {m : ℕ}

abbrev OrdinaryLabel (m j : ℕ) := ↥(charges false m j)
abbrev Datum (m j : ℕ) := ∀ d : OrdinaryLabel m j, ↥(inputSpace m j d.val)

theorem finite_datum (m j : ℕ) : Module.Finite ℂ (Datum m j) := by
  letI (d : OrdinaryLabel m j) : Module.Finite ℂ (inputSpace m j d.val) :=
    (pair_dimension _ _ _).1
  unfold Datum
  infer_instance

theorem datum_dim (hm : Large m R) (hj : j ≤ R) :
    finrank ℂ (Datum m j) = count false m j := by
  letI (d : OrdinaryLabel m j) : Module.Finite ℂ (inputSpace m j d.val) :=
    (pair_dimension _ _ _).1
  unfold Datum count
  rw [finrank_pi_fintype,sum_subtype (charges false m j)
    (p:=fun d => d ∈ charges false m j) (fun _ => Iff.rfl)]
  exact sum_congr rfl fun d _ => (population hm hj d.prop).dimension

def ordinarySum (N j : ℕ) (t : ℂ) : Datum (N+1) j →ₗ[ℂ] P N where
  toFun x := ∑ d, ordinaryMap N t _ _ (x d).val
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [smul_sum]

def regularSpace (N j : ℕ) (t : ℂ) : Submodule ℂ (P N) :=
  LinearMap.range (ordinarySum N j t)

theorem regular_le_disk (hm : Large (N+1) R) (hj : j ≤ R) (t : ℂ) :
    regularSpace N j t ≤ disk N (blockDegree (N+1) j) t := by
  rintro p ⟨x,rfl⟩
  change ∑ d, ordinaryMap N t _ _ (x d).val ∈ disk N (blockDegree (N+1) j) t
  apply Submodule.sum_mem
  intro d _
  rw [← (population hm hj d.prop).grade]
  exact ordinary_mem (x d).prop.1 N t

end FQHEResearch.PairedH03
