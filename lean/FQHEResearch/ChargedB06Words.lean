import FQHEResearch.ChargedB06Translation

/-! The occupation keys in B.29 are faithful on exponent arrays, up
to permutation. All uses have fewer than sixteen particles. -/

namespace FQHEResearch.ChargedB06

variable {n : ℕ}

def word (a : Fin n → ℕ) := ∑ i, orb (a i)

theorem orb_eq (i : ℕ) : orb i = 16^i := by
  rw [orb, Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

theorem count_eq (a i : ℕ) : count a i = a / 16^i % 16 := by
  rw [count, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem count_orb (i j : ℕ) : count (orb i) j = if i=j then 1 else 0 := by
  rw [orb_eq, count_eq]
  rcases Nat.lt_trichotomy i j with h|h|h
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<16) h), Nat.zero_mod, if_neg h.ne]
  · subst i
    rw [Nat.div_self (Nat.pow_pos (by decide : 0<16)), if_pos rfl]
  · rw [Nat.pow_div h.le (by decide : 0<16), if_neg h.ne']
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i-j ≠ 0 by omega)
    rw [hk, pow_succ, Nat.mul_mod_left]

private theorem count_add {a b : ℕ} (h : ∀ i, count a i + count b i < 16)
    (i : ℕ) : count (a+b) i = count a i + count b i := by
  simp only [count_eq] at *
  induction i generalizing a b with
  | zero =>
    have h0 := h 0
    simp only [pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0
    simp only [pow_zero, Nat.div_one] at h0
    have he : (a+b)/16 = a/16 + b/16 := by
      apply ((Nat.div_mod_unique (a := a+b) (c := a%16+b%16) (by decide : 0<16)).mpr
        ⟨?_, h0⟩).1
      rw [Nat.mul_add, Nat.add_add_add_comm, Nat.mod_add_div, Nat.mod_add_div]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, he, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul]
    apply ih
    intro k
    simpa only [pow_succ', Nat.div_div_eq_div_mul] using h (k+1)

theorem count_word (hn : n < 16) (a : Fin n → ℕ) (x : ℕ) :
    count (word a) x = (Finset.univ.filter fun i => a i = x).card := by
  unfold word
  suffices ∀ (s : Finset (Fin n)) (j : ℕ), count (∑ i ∈ s, orb (a i)) j =
      (s.filter fun i => a i = j).card from this _ x
  intro s
  induction s using Finset.induction_on with
  | empty => simp [count]
  | @insert i s hi ih =>
    intro j
    have hb (k : ℕ) : count (orb (a i)) k + count (∑ l ∈ s, orb (a l)) k < 16 := by
      rw [count_orb, ih]
      have hm := Finset.card_filter_le s (fun l => a l = k)
      have he := Finset.card_le_univ (insert i s)
      rw [Finset.card_insert_of_not_mem hi, Fintype.card_fin] at he
      split <;> omega
    rw [Finset.sum_insert hi, count_add hb, count_orb, ih, Finset.filter_insert]
    by_cases he : a i = j <;> simp [he, hi, add_comm]

theorem word_permute (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    word (a ∘ σ) = word a := Equiv.sum_comp σ (fun i => orb (a i))

theorem word_injective_mod_perm (hn : n < 16) {a b : Fin n → ℕ} (h : word a = word b) :
    ∃ σ : Equiv.Perm (Fin n), b ∘ σ = a := by
  have hc (x : ℕ) : Fintype.card {i // a i = x} = Fintype.card {i // b i = x} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← count_word hn, h, count_word hn]
  let e (x : ℕ) := Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

end FQHEResearch.ChargedB06
