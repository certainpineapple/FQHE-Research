import FQHEResearch.StaticD06BandRows
import FQHEResearch.StaticD06RowMass

/-! Uniform analysis and synthesis on every outgoing jet of (D.2).
The loss includes the lowest possible outgoing degree M−p. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

def rate (p M : ℕ) := loss (M-p) (cutoff p)

theorem rate_nonneg (p M : ℕ) : 0 ≤ rate p M := loss_nonneg _ _

variable {p M : ℕ} {e : Edge} {F : Wave 4}

theorem outgoing_bounds {q : ℕ} (hq : q ∈ Finset.range (p+2)) (M : ℕ) (c : Spin) :
    M-p-3 ≤ outgoing M q c ∧ outgoing (cutoff p) q c ≤ cutoff p+4 := by
  rw [Finset.mem_range] at hq
  have h := arity_bound c
  unfold outgoing
  omega

theorem carries_row {q : ℕ} (hm : p ≤ M) (hq : q ∈ Finset.range (p+2))
    (e : Edge) (c : Spin) (i : Channel) :
    Carries e M (cutoff p) (outgoing M q c) (outgoing (cutoff p) q c) (outputRow e q c i) := by
  rw [Finset.mem_range] at hq
  exact output_grade (by omega) (by unfold cutoff; omega) _ _ _

theorem contact_project (hm : p ≤ M) (hf : F ∈ Lifts M 0) (a : Incident e) :
    oscillatorContact p M e (window M (cutoff p) a.val F) ≤ oscillatorContact p M e F := by
  refine Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (mul_nonneg (scale_pos _).le (jetFactor_nonneg _ _ _))
  have h := carries_row hm hq e c i hf
  rw [h.2 a]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (slice_norm h.1 _ _) 2)
    (Nat.cast_nonneg _)

theorem contact_analysis (hm : p ≤ M) (e : Edge) (hf : F ∈ Lifts M 0) :
    (∑ a : Incident e, oscillatorContact p M e (window M (cutoff p) a.val F)) ≤
      (1+rate p M) * oscillatorContact p M e F := by
  unfold oscillatorContact
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (scale_pos _).le (jetFactor_nonneg _ _ _))
  simp only [fockMass,← Finset.sum_div,← mul_div_assoc]
  obtain ⟨hd,hD⟩ := outgoing_bounds hq M c
  exact div_le_div_of_nonneg_right (carry_analysis (carries_row hm hq e c i)
    (m := M-p) hd hD hf) (Nat.cast_nonneg _)

theorem contact_synthesis (hm : p ≤ M) (hf : F ∈ Lifts M 0)
    (hs : Synthesized M (cutoff p) e F) :
    (1-rate p M) * oscillatorContact p M e F ≤
      ∑ a : Incident e, oscillatorContact p M e (window M (cutoff p) a.val F) := by
  unfold oscillatorContact
  rw [Finset.sum_comm (s := Finset.univ (α := Incident e)),Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Incident e)),Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Incident e)),Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (scale_pos _).le (jetFactor_nonneg _ _ _))
  simp only [fockMass,← Finset.sum_div,← mul_div_assoc]
  obtain ⟨hd,hD⟩ := outgoing_bounds hq M c
  exact div_le_div_of_nonneg_right (carry_synthesis (carries_row hm hq e c i)
    (m := M-p) hd hD hf hs) (Nat.cast_nonneg _)

end
end FQHEResearch.StaticD06
