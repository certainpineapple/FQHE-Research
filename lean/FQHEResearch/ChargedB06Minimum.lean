import FQHEResearch.ChargedB06Admissible

/-! Removal of a minimal exponent, including both degree bounds. -/

namespace FQHEResearch.ChargedB06

variable {n f D l k lo d x : ℕ}

theorem Allowed.remove {a : Fin (n+1) → ℕ} (h : Allowed f D l k lo d a) (hd : d ≤ D)
    (hm : ∀ i, a 0 ≤ a i) :
    start f D l n k lo d ≤ a 0 ∧ a 0 ≤ min f (d/(n+1)) ∧
      Allowed f D l (k+1) (a 0) (d-a 0) (fun i : Fin n => a i.succ) := by
  have he := h.degree
  rw [Fin.sum_univ_succ] at he
  have hb := h.bound 0
  have ho := h.order {0} (Finset.singleton_nonempty _)
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.add_sub_cancel] at ho
  have hu : (∑ i : Fin n, a i.succ) ≤ n*f := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h.bound (Fin.succ i)).2))
  have ht : a 0 * (n+1) ≤ d := by
    rw [← h.degree, mul_comm]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)
  refine ⟨by unfold start; omega, le_min hb.2 ((Nat.le_div_iff_mul_le (by omega)).mpr ht),
    fun i => ⟨hm _, (h.bound _).2⟩, by omega, ?_⟩
  intro s _
  have hh := h.order (front s) ⟨0, Finset.mem_insert_self _ _⟩
  rw [front_sum, front_card] at hh
  rw [show k+1+s.card-1 = k+(s.card+1)-1 by omega]
  omega

theorem allowed_cons (hd : d ≤ D) (hl : start f D l n k lo d ≤ x)
    (hu : x ≤ min f (d/(n+1))) {a : Fin n → ℕ}
    (h : Allowed f D l (k+1) x (d-x) a) :
    Allowed f D l k lo d (Fin.cons x a) := by
  unfold start at hl
  have hxd : x ≤ d := (le_min_iff.mp hu).2.trans (Nat.div_le_self _ _)
  have hm (i : Fin (n+1)) : x ≤ (Fin.cons x a : Fin (n+1) → ℕ) i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using (h.bound j).1
  refine ⟨?_, ?_, order_front _ (by simpa only [Fin.cons_zero] using hm) ?_⟩
  · intro i
    refine ⟨(le_max_left _ _).trans (hl.trans (hm i)), ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (le_min_iff.mp hu).1
    · simpa using (h.bound j).2
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h.degree]
    omega
  · intro u
    rw [front_sum, front_card]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases u.eq_empty_or_nonempty with rfl|hn
    · simp only [Finset.card_empty, zero_add, Nat.add_sub_cancel, Finset.sum_empty]
      omega
    · have hh := h.order u hn
      rw [show k+(u.card+1)-1 = k+1+u.card-1 by omega]
      omega

end FQHEResearch.ChargedB06
