import FQHEResearch.StaticD06Phase
import FQHEResearch.StaticD06Modes

/-! Necessity and sufficiency of the two parity tests and pair exchange
for the complete permutation character in the matching bands. -/

namespace FQHEResearch.StaticD06
noncomputable section

variable {p M : ℕ} {x : Band}

theorem Covariant.parities (h : Covariant p M x) {t : I} {j k : ℕ}
    (hn : x (t,j,k) ≠ 0) :
    j % 2 = (p-1) % 2 ∧ k % 2 = (p-1) % 2 := by
  have hp := permute_of_covariant h t j k
  have hl := h.2 (t,false,true,false) j k
  have hr := h.2 (t,false,false,true) j k
  simp only [crossing_eq,oriented,turn,if_true,Bool.false_eq_true,if_false,
    mul_one,one_mul] at hl hr
  constructor
  · apply phase_eq.mp
    apply mul_right_cancel₀ hn
    rw [hl,mul_comm (χ p t),mul_assoc,← hp]
  · apply phase_eq.mp
    apply mul_right_cancel₀ hn
    rw [hr,mul_comm (χ p t),mul_assoc,← hp]

theorem band_statistics (hm : cutoff p ≤ M) (h : Covariant p M x) :
    Statistics p (M%2) x := by
  refine ⟨fun t j k hn => ⟨h.1 t j k hn,h.parities hn⟩,?_,permute_of_covariant h⟩
  intro t j k
  have he : phase (M-(j+k)) * x (t,k,j) = x (t,j,k) := by
    simpa [oriented,crossing_eq,turn,← permute_of_covariant h] using h.2 (t,true,false,false) j k
  by_cases hn : x (t,j,k) = 0
  · rw [hn,mul_zero]
    rw [hn] at he
    exact (mul_eq_zero.mp he).resolve_left (by unfold phase; exact pow_ne_zero _ (by norm_num))
  have hsum := h.1 t j k hn
  have hp := h.parities hn
  rw [phase_mod,show (M-(j+k))%2 = M%2 by omega] at he
  rw [← he,← mul_assoc,sign_sq,one_mul]

theorem Statistics.covariant (hm : cutoff p ≤ M) (h : Statistics p (M%2) x) :
    Covariant p M x := by
  refine ⟨fun t j k hn => (h.support t j k hn).1,?_⟩
  intro f j k
  rw [oriented,crossing_eq,h.exchange f.1 j k]
  by_cases hn : x (f.1,j,k) = 0
  · have hz : x (0,j,k) = 0 := by
      rw [h.permute f.1 j k] at hn
      exact (mul_eq_zero.mp hn).resolve_left (by unfold χ; split <;> simp)
    simp [hn,hz]
  obtain ⟨hs,hj,hk⟩ := h.support _ _ _ hn
  have ht : turn f.2.1 (M-(j+k)) = if f.2.1 then sign (M%2) else 1 := by
    rw [turn,phase_mod,show (M-(j+k))%2 = M%2 by omega]
  have hl : turn f.2.2.1 j = turn f.2.2.1 (p-1) := by rw [turn,turn,phase_eq.mpr hj]
  have hr : turn f.2.2.2 k = turn f.2.2.2 (p-1) := by rw [turn,turn,phase_eq.mpr hk]
  rw [hl,hr,ht,h.permute f.1 j k]
  split
  · have hs' : sign (M%2) ^ 2 = 1 := by rw [sq,sign_sq]
    ring_nf
    rw [hs']
    ring
  · ring

end
end FQHEResearch.StaticD06
