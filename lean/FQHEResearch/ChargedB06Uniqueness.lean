import FQHEResearch.ChargedB06Solutions

/-! The last r entries separate *all* translation solutions. The proof
uses the square minor on the first m columns and the first m rows. -/

namespace FQHEResearch.ChargedB06

private theorem eval_truncated {m : ℕ} {x : ℕ → ℂ} (hx : ∀ i, m ≤ i → x i = 0)
    (r : Row) : eval x r = ∑ j : Fin m, (entry r j.val : ℂ) * x j.val := by
  induction r with
  | nil => simp [entry, pack, eval]
  | cons a r ih =>
    obtain ⟨i,c⟩ := a
    have he (j : ℕ) : entry ((i,c)::r) j = c * (if i=j then 1 else 0) + entry r j := rfl
    rw [eval, ih]
    simp only [he, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    by_cases hi : i < m
    · rw [Finset.sum_eq_single (⟨i,hi⟩ : Fin m)]
      · simp
      · intro j _ hj
        simp [show i ≠ j.val from fun h => hj (Fin.ext h.symm)]
      · simp
    · rw [hx i (by omega), mul_zero, eq_comm]
      exact Finset.sum_eq_zero fun j _ => by simp [show i ≠ j.val by omega]

namespace Data

variable {d : Data} (h : d.Verified)
include h

theorem Verified.unique {c : ℕ → ℂ} (hc : c ∈ highest d.N d.f d.D)
    (hz : ∀ i < d.r, c (d.cols.key (d.m+i)) = 0) : c = 0 := by
  let x := fun j => if j < d.cols.size then c (d.cols.key j) else 0
  have hx (i : ℕ) (hi : d.m ≤ i) : x i = 0 := by
    unfold x
    split
    next hn =>
      rw [h.width] at hn
      simpa only [Nat.add_sub_of_le hi] using hz (i-d.m) (by omega)
    next => rfl
  have hc' := Table.exact_of_check h.cols
  have hr := Table.exact_of_check h.rows
  have he : read d.cols x = c := by
    conv => rhs; rw [← hc'.restore hc.1]
    funext k
    by_cases hk : d.cols.pos k < d.cols.size <;> simp only [read, x, hk, ↓reduceIte]
  have hs (i : ℕ) (hi : i < d.m) : step d.cols.size i d.u (d.row i) (d.earlier i) = true := by
    have ht := (Bool.and_eq_true_iff.mp (run_at h.equations (hi.trans_le h.height))).2
    simpa only [if_pos hi] using ht
  have hv (i : Fin d.m) : ∑ j : Fin d.m, (entry (d.row i.val) j.val : ℂ) * x j.val = 0 := by
    rw [← eval_truncated hx, row, ← translation_read, he]
    exact hc.2 _ (hr.mem i.val (i.isLt.trans_le h.height))
  have hzero := echelon d.u d.row d.earlier
    (fun j hj => by simp [u, Nat.not_lt.mpr hj]) hs (fun j => x j.val) hv
  have hall (i : ℕ) : x i = 0 := by
    by_cases hi : i < d.m
    · exact congrFun hzero ⟨i,hi⟩
    · exact hx i (by omega)
  rw [← he]
  funext k
  simp [read, hall]

end Data
end FQHEResearch.ChargedB06
