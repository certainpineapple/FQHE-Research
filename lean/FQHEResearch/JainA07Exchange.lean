import FQHEResearch.JainA07Adjoint

/-! The exchange character is preserved by both ladders and the
entire projected series. -/

namespace FQHEResearch.JainA07
open JainA01LocalRieszDirection JainA01LocalStatistics
open JainA02LadderAlgebra JainA02PhysicalHilbert

variable {M p : ℕ} {f : H 5 M}

theorem up_exchange (hf : f ∈ exchangeSpace p M) : up f ∈ exchangeSpace p M := by
  rw [exchange_mem] at hf ⊢
  intro σ
  rw [up,permH_raise,hf,map_smul]

theorem down_exchange (hf : f ∈ exchangeSpace p M) : down f ∈ exchangeSpace p M := by
  rw [exchange_mem] at hf ⊢
  intro σ
  rw [down,permH_lower,hf,map_smul]

theorem zed_exchange (hf : f ∈ exchangeSpace p M) : zed f ∈ exchangeSpace p M := by
  rw [exchange_mem] at hf ⊢
  intro σ
  rw [zed,permH_z,hf,map_smul]

theorem iterate_exchange {A : H 5 M →ₗ[ℂ] H 5 M}
    (hA : ∀ g ∈ exchangeSpace p M, A g ∈ exchangeSpace p M)
    (hf : f ∈ exchangeSpace p M) (r : ℕ) : descent A r f ∈ exchangeSpace p M := by
  induction r with
  | zero => exact hf
  | succ r ih => exact hA _ ih

theorem up_iterate (hf : f ∈ exchangeSpace p M) (r : ℕ) :
    descent up r f ∈ exchangeSpace p M :=
  iterate_exchange (fun _ h => up_exchange h) hf r

theorem block_exchange (hf : f ∈ exchangeSpace p M) (r : ℕ) :
    block r f ∈ exchangeSpace p M :=
  iterate_exchange (fun _ h => down_exchange h) (up_iterate hf r) r

theorem series_exchange (hf : f ∈ exchangeSpace p M) (n t : ℕ) :
    series n t f ∈ exchangeSpace p M := by
  apply Submodule.sum_mem
  intro r _
  exact (exchangeSpace p M).smul_mem _ (block_exchange hf r)

end FQHEResearch.JainA07