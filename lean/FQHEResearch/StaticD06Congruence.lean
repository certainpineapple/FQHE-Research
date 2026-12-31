import FQHEResearch.StaticD06Observations
import FQHEResearch.StaticD06RowMass
import FQHEResearch.StaticD05OscillatorJets

/-! Contact on a pair only sees the residue modulo the thickened
diagonal, also in the two negative-degree channels. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

variable {e : Edge} {f : P 4} {F G : Wave 4} {p q : ℕ}

theorem extract_zero (h : line e^(q+1) ∣ f) : extract e q f = 0 := by
  have hz : mid e ((diff e^q) f) = 0 := by
    induction q generalizing f with
    | zero => exact mid_zero (by simpa using h)
    | succ q ih =>
      rw [pow_succ,Module.End.mul_apply]
      exact ih (diff_order h)
  rw [extract,LinearMap.smul_apply,LinearMap.comp_apply,hz,smul_zero]

theorem component_zero (h : ∀ s, line e^(p+3) ∣ F s) (hq : q ∈ Finset.range (p+2))
    (c b : Spin) : component e q c b F = 0 := by
  rw [Finset.mem_range] at hq
  have hb := arity_bound b
  unfold component
  split
  · rw [LinearMap.comp_apply]
    exact extract_zero ((pow_dvd_pow _ (by omega : q+arity b-2+1 ≤ p+3)).trans (h _))
  · rfl

theorem contact_congr (h : ∀ s, line e^(p+3) ∣ F s-G s) (M : ℕ) :
    oscillatorContact p M e F = oscillatorContact p M e G := by
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun c _ => ?_
  have he (b : Spin) : component e q c b F = component e q c b G := by
    rw [← sub_eq_zero,← map_sub]
    exact component_zero (F := F-G) h hq c b
  simp only [output_apply,he]

end
end FQHEResearch.StaticD06
