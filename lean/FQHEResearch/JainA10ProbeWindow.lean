import FQHEResearch.JainA10ProbeRowDegree

namespace FQHEResearch.JainA10Probe
open Polynomial JainA02RelativeIdeal JainA05RankStability.Exterior JainA05Detector
open JainA05LocalRows JainA05RowSweep JainA05RowProducts

variable {q p m : ℕ}

/-- Assign shifted weights s+1 and s to each pair of dedicated rows. -/
def costs (s : ℕ) (d : Fin (q+1) → ℕ) : (m : ℕ) → Fin (q+2*m+1) → ℕ
  | 0 => d
  | m+1 => prepend (s+1) s (costs s d m)

theorem costs_sum (s : ℕ) (d : Fin (q+1) → ℕ) (m : ℕ) :
    (∑ i, costs s d m i) = m*(2*s+1) + ∑ i, d i := by
  induction m with
  | zero => simp [costs]
  | succ m ih =>
    have he {n : ℕ} (e : Fin (n+1) → ℕ) :
        (∑ i, prepend (s+1) s e i) = (s+1) + (s + ∑ i, e i) := by
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      simp only [Fin.succ_zero_eq_one,prepend_zero,prepend_one,prepend_succ]
    rw [costs]
    exact (he (costs s d m)).trans (by rw [ih];ring)

theorem costs_bound (p s : ℕ) (d : Fin (q+1) → ℕ)
    (R : Fin (q+1) → Row) (hR : ∀ i, Bound (R i) (d i))
    (w : Fin m → ℂ) (r : Fin m → Polynomial ℂ)
    (hr : ∀ i, (dedicated p (w i) (r i)).natDegree ≤ s) (j : Fin (q+2*m+1)) :
    Bound (pairs p R m w r j) (costs s d m j) := by
  induction m with
  | zero => exact hR j
  | succ m ih =>
    rw [pairs,costs]
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun l => ?_) i) j
    · exact ⟨fun _ => Nat.lt_succ_of_le (hr 0), by simp [E]⟩
    · exact ⟨fun hn => (hn rfl).elim,le_trans (natDegree_C_mul_le _ _) (hr 0)⟩
    · rw [prepend_succ,prepend_succ]
      exact ih _ _ (fun i => hr i.succ) _

/-- The exact budget (A.2) in zero-based particle notation, k=q+1. -/
def window (q p T : ℕ) :=
  T + p*((3*(q+1)).choose 2 - (q+1).choose 2) +
    (q+1)^2*(p+2) + (q+1)*(2*s₀ q p-1)

theorem budget (p T : ℕ) (d : Fin (q+1) → ℕ)
    (hd : (∑ i, d i) + p*(q+1).choose 2 ≤ T+(q+1)) :
    (∑ i, costs (s₀ q p) (fun j => d j + (q+1)*(p+2)) (q+1) i) +
      p*(ambient q + 1).choose 2 ≤ window q p T + (ambient q + 1) := by
  have he : ambient q + 1 = 3*(q+1) := by unfold ambient; omega
  have hc : (q+1).choose 2 ≤ (3*(q+1)).choose 2 :=
    Nat.choose_le_choose 2 (by omega)
  have hs : 2*s₀ q p+1 = (2*s₀ q p-1)+2 := by unfold s₀; omega
  have hv : p * (3*(q+1)).choose 2 =
      p * ((3*(q+1)).choose 2 - (q+1).choose 2) + p*(q+1).choose 2 := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hc]
  rw [costs_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,he,hv,window,hs,Nat.mul_add _ _ 2,← mul_assoc (q+1) (q+1),← pow_two]
  omega

theorem probe_bound (hp : 1 ≤ p) (w : Fin (q+1) → ℂ)
    (r : Fin (q+1) → Row) (d : Fin (q+1) → ℕ) (hr : ∀ i, Bound (r i) (d i))
    {T : ℕ} (hd : (∑ i, d i) + p*(q+1).choose 2 ≤ T+(q+1)) :
    (probe p w r).totalDegree ≤ window q p T :=
  det_bound hp _ _
    (costs_bound p (s₀ q p) _ (active p w ∘ r) (fun i => active_bound p w (hr i))
      w (remainder p w) (dedicated_degree p w))
    (budget p T d hd)

end FQHEResearch.JainA10Probe
