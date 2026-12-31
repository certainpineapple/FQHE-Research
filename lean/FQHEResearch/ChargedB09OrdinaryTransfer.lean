import FQHEResearch.ChargedB09SparseInverse

namespace FQHEResearch.ChargedB09

/-- No ordinary supported coefficient can have a promoted bit set. -/
theorem supported_ordinary_bound {k L : ℕ} {x : ℕ → ℂ}
    (hs : Supported k 0 L x) {r : ℕ} (hn : x r ≠ 0) : r < 1024 := by
  have hv := hs r hn
  unfold valid at hv
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  obtain ⟨⟨⟨hr,hlen⟩,hh⟩,hg⟩ := hv
  have hz (j : ℕ) (hj : 10≤j) : r.testBit j = false := by
    by_cases hb : j < 14+2*k
    · apply Bool.eq_false_iff.mpr
      intro he
      have hm : j ∈ (occupied k r).filter (fun a => decide (10≤a)) :=
        List.mem_filter.mpr ⟨(occupied_mem_bit k r j).mpr ⟨hb,he⟩,by simpa using hj⟩
      have hp : 0 < ((occupied k r).filter (fun a => decide (10≤a))).length :=
        List.length_pos_iff_exists_mem.mpr ⟨j,hm⟩
      change ((occupied k r).filter (fun a=>decide (10≤a))).length=0 at hh
      rw [hh] at hp
      omega
    · exact Nat.testBit_lt_two_pow (hr.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have he : r%2^10=r := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j<10
    · simp [hj]
    · simp [hj,hz j (by omega)]
  have hb := Nat.mod_lt r (Nat.two_pow_pos 10)
  rwa [he] at hb

theorem raised_high_zero (x : ℕ → ℂ) (h : ∀ r, 1024≤r → x r=0)
    (q j : ℕ) (hj : 10≤j) : raised x q j=0 := by
  unfold raised
  have hpow : 1024 ≤ 2^j := by
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  have hz : x (q+2^j)=0 := h _ (by omega)
  split <;> simp [hz]

/-- The original ordinary Highest 0 and ordinary sector Highest k
are identical, since every high-shell transpose term has zero input
coefficient. The guard j≠9 prevents crossing shells. -/
theorem ordinary_highest_transfer (k k' : ℕ) (x : ℕ → ℂ)
    (h : ∀ r, 1024≤r → x r=0) :
    Highest k x ↔ Highest k' x := by
  have he (d q : ℕ) : pairing x (trans d q) =
      ∑ j ∈ Finset.range 10, raised x q j := by
    rw [trans_eq,show 13+2*d=10+(3+2*d) by omega,Finset.sum_range_add]
    have hz : (∑ j ∈ Finset.range (3+2*d), raised x q (10+j))=0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact raised_high_zero x h q _ (by omega)
    rw [hz,add_zero]
  constructor
  · intro hx q
    rw [he k' q,← he k q]
    exact hx q
  · intro hx q
    rw [he k q,← he k' q]
    exact hx q

/-- Ordinary witnesses in the archive carry Supported 2 0 and
Highest 0; normalize them into the k=2,h=0 finite exterior block. -/
theorem normalizeOrdinary_HW (L : ℕ) (x : ℕ → ℂ)
    (hs : Supported 2 0 L x) (hh : Highest 0 x) :
    exteriorUpAction 2 0 (normalizeSparse 2 0 x) = 0 := by
  have hz (r : ℕ) (hr : 1024≤r) : x r=0 := by
    by_contra hn
    have h := supported_ordinary_bound hs hn
    omega
  exact normalizeSparse_HW 2 0 L x hs ((ordinary_highest_transfer 0 2 x hz).mp hh)

end FQHEResearch.ChargedB09
