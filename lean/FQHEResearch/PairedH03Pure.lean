import FQHEResearch.PairedH03PureUpper

/-! Identification of the paired subspace at the critical coupling.
No magnetic-flux cutoff or parity restriction is used. -/
noncomputable section
namespace FQHEResearch.PairedH03
open MvPolynomial Finset JainA02RelativeIdeal

def pureSpace (N j : ℕ) : Submodule ℂ (P N) where
  carrier := {p | PurePair N j p}
  zero_mem' := ⟨Submodule.zero_mem _,by intro k s f hf i l hil; rw [map_zero]; exact dvd_zero _⟩
  add_mem' := by
    rintro p q ⟨hp,hp'⟩ ⟨hq,hq'⟩
    refine ⟨Submodule.add_mem _ hp hq,?_⟩
    intro k s f hf i l hil
    rw [map_add]
    exact dvd_add (hp' f hf i l hil) (hq' f hf i l hil)
  smul_mem' := by
    rintro z p ⟨hp,he⟩
    refine ⟨Submodule.smul_mem _ _ hp,?_⟩
    intro k s f hf i l hil
    rw [map_smul,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (he f hf i l hil) _

variable {N j R : ℕ}

theorem paired_le_pure : pairedSpace N j ≤ pureSpace N j := by
  apply Submodule.span_le.mpr
  rintro p ⟨a,c,n,_,_,he,q,hq,rfl⟩
  exact ⟨by rw [← he]; exact average_in_disk hq.1, average_eighth q⟩

theorem paired_exact (hm : Large (N+1) R) (hj : j ≤ R) :
    pairedSpace N j = pureSpace N j ∧
      Module.finrank ℂ (pairedSpace N j) = count true (N+1) j := by
  have h : ∀ p ∈ pureSpace N j, PurePair N j p := fun _ hp => hp
  letI := pure_finite h
  have h₁ := paired_lower hm hj
  have h₂ := pure_upper hm hj h
  have h₃ := Submodule.finrank_mono (paired_le_pure (N:=N) (j:=j))
  exact ⟨Submodule.eq_of_le_of_finrank_le paired_le_pure (h₂.trans h₁),
    le_antisymm (h₃.trans h₂) h₁⟩

theorem paired_electron (p : ℕ) (hm : Large (N+1) R) (hj : j ≤ R) :
    let L := leftMul (JainA02PhysicalDelta.Delta N^(p-1))
    (pairedSpace N j).map L ≤ electron N p (blockDegree (N+1) j) critical ∧
      Module.finrank ℂ ((pairedSpace N j).map L) = count true (N+1) j := by
  letI : NoZeroDivisors (P N) := finiteMvPolynomial_noZeroDivisors ℂ _
  refine ⟨Submodule.map_mono paired_le_disk,?_⟩
  have hi := leftMul_inj (pow_ne_zero (p-1) (JainA02PhysicalDelta.Delta_ne N))
  exact (Submodule.equivMapOfInjective _ hi (pairedSpace N j)).finrank_eq.symm.trans
    (paired_exact hm hj).2

end FQHEResearch.PairedH03
