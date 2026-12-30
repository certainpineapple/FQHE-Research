import FQHEResearch.LaughlinE03Gap

/-! Low-index products vanish before any triangular inversion, (39)–(42). -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Finset

variable {s m k : ℕ}

private theorem gap_of_nonzero (u : Fin k → ℕ) (hm : 4*k ≤ m+4)
    (h : ∏ i, z s (u i) ∉ I s m)
    (ih : ∀ v, Earlier v u → ∑ l, v l = ∑ l, u l → ∏ l, z s (v l) ∈ I s m)
    (i : Fin k) : i.val * 2 ≤ u i := by
  cases k
  · exact Fin.elim0 i
  induction i using Fin.induction with
  | zero => simp
  | succ j hj =>
    by_contra ht
    simp only [Fin.val_succ] at ht
    change j.val * 2 ≤ u j.castSucc at hj
    have hij : j.castSucc < j.succ := Fin.castSucc_lt_succ j
    let f := ∏ l ∈ (univ.erase j.castSucc).erase j.succ, z s (u l)
    have low : ∀ p r, p < u j.castSucc → p+r = u j.castSucc + u j.succ →
        f * (z s p * z s r) ∈ I s m := by
      intro p r hp he
      obtain ⟨v,hv,hw,heq⟩ := replace_pair (s := s) u hij p r hp he
      rw [show f * (z s p * z s r) = _ from heq.symm]
      exact ih v hv hw
    apply h
    have he : ∏ i, z s (u i) = f * (z s (u j.castSucc) * z s (u j.succ)) := by
      rw [← prod_erase_mul _ _ (mem_univ j.castSucc),
        ← prod_erase_mul _ _ (show j.succ ∈ univ.erase j.castSucc by simp [hij.ne']),
        mul_assoc, mul_comm (z s (u j.succ))]
    rw [he]
    by_cases hle : u j.castSucc ≤ u j.succ
    · exact straighten f hle (by omega) (by omega) low
    · rw [mul_comm (z s (u j.castSucc))]
      exact low _ _ (by omega) (by omega)

theorem low_vanish (u : Fin k → ℕ) (hm : 4*k ≤ m+4) (hu : ∑ i, u i < k * (k-1)) :
    ∏ i, z s (u i) ∈ I s m := by
  induction u using (earlier_wf k).induction with
  | h u ih =>
    by_contra h
    have hf := gap_of_nonzero u hm h (fun v hv hw => ih v hv (hw ▸ hu))
    have hle := sum_le_sum (s := univ) (fun i _ => hf i)
    rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id_mul_two] at hle
    exact not_le_of_gt hu hle

theorem prefix_vanish (u : Fin k → ℕ) (hu : Monotone u) (r : ℕ)
    (h : 2*r+3 ≤ Fintype.card {i // u i ≤ r}) (hm : 4*r+4 ≤ m) :
    ∏ i, z s (u i) ∈ I s m := by
  have hk : 2*r+3 ≤ k := by
    simpa using h.trans (Fintype.card_subtype_le (fun i => u i ≤ r))
  let e : Fin (r+2) → Fin k := Fin.castLE (by omega)
  have hb (i : Fin (r+2)) : u (e i) ≤ r := by
    apply (Tuple.lt_card_le_iff_apply_le_of_monotone u r hu (e i)).mp
    change i.val < _
    omega
  have he : ∑ i, u (e i) < (r+2)*(r+2-1) := by
    refine lt_of_le_of_lt (sum_le_sum (fun i _ => hb i)) ?_
    simp
  have hs := low_vanish (s := s) (m := m) (u ∘ e) (by omega) he
  have hi : Function.Injective e := Fin.castLE_injective _
  let t := univ.image e
  rw [← prod_sdiff (subset_univ t), show (∏ i ∈ t, z s (u i)) = _ from
    prod_image (f := fun i => z s (u i)) hi.injOn]
  exact Ideal.mul_mem_left _ _ hs

end FQHEResearch.LaughlinE03