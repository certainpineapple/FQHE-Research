import FQHEResearch.LaughlinE05Schmidt
import FQHEResearch.LaughlinE05NewRank

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04
noncomputable section

variable {N m ℓ a r p : ℕ}

/-- Each orbital-sum component must be in the column space of the
Slater coefficient matrix of the full spherical state. -/
def schmidtSpaces (N m ℓ a : ℕ) : Submodule ℝ (State a (ℓ-1)) :=
  ⨅ S, (orbitalSpan a (N-a) m (ℓ-1) (m*(N-1)-ℓ) S).comap
    (amplitudes a (ℓ-1) S (m*(N-1)))

theorem schmidt_eq_target (hr : 2 ≤ r) (hm : m = 2*r-1) (hl : 2 ≤ ℓ)
    (hh : ℓ ≤ N-1) (ha : a ≤ N) :
    schmidtSpaces N m ℓ a = target (ℓ-1) (m := m) (r := r) (by omega) a := by
  have h := polar_parameters hr hm hl hh ha
  ext x
  rw [schmidtSpaces,Submodule.mem_iInf]
  simp only [Submodule.mem_comap]
  have he : a + (N-a) = N := Nat.add_sub_of_le ha
  by_cases hz : a = 0
  · subst a
    simp only [target,if_true,Submodule.mem_top,iff_true]
    simpa only [Schmidt,he] using vacuum_schmidt h x
  rw [target_pos _ (by omega),window_iff_schmidt h (by omega),Schmidt,he]

/-- Exact minimum, allowing arbitrary complex local matrices subject to
positivity of the total Hamiltonian on every sector. -/
theorem minimum_interaction_order (hr : 2 ≤ r) (hm : m = 2*r-1)
    (hl : 2 ≤ ℓ) (hh : ℓ ≤ N-1) :
    Realizes (m*(N-1)) p (schmidtSpaces N m ℓ) ↔ order r ℓ ≤ p := by
  have hf : ℓ-1 ≤ m*(N-1) :=
    le_trans (by omega : ℓ-1 ≤ N-1) (Nat.le_mul_of_pos_left _ (by omega))
  have h := @minimum_order m r (ℓ-1) (m*(N-1)) p hr (by omega) hf (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at h
  rw [← h]
  unfold Realizes
  apply exists_congr
  intro M
  apply and_congr_right
  intro _
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [schmidt_eq_target hr hm hl hh (show a ≤ N by omega)]

theorem minimum_large (hr : 2 ≤ r) (hm : m = 2*r-1)
    (hl : 2 ≤ ℓ) (hh : ℓ ≤ N-1) (hw : r*(r-1) ≤ ℓ) :
    Realizes (m*(N-1)) p (schmidtSpaces N m ℓ) ↔ r ≤ p := by
  rw [minimum_interaction_order hr hm hl hh,order_large hr hl hw]

end
end FQHEResearch.LaughlinE05
