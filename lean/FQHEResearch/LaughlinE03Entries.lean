import FQHEResearch.LaughlinE03Grid

/-! Each nonvanishing Leibniz term has exactly one auxiliary power. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open PowerSeries Sum Equiv

variable {s a m : ℕ}

def amp (σ : Perm (Fin s ⊕ Fin a)) : ℂ :=
  ((Perm.sign σ : ℤ) : ℂ) * diag s (topShift (assignment σ))

theorem grid_term (σ : Perm (Fin s ⊕ Fin a)) (h : Fits (assignment σ)) (m : ℕ) :
    term m σ =
      C _ (amp σ • ∏ i, label s m (botShift (assignment σ) i)) *
        X ^ code a (topShift (assignment σ)) := by
  let v := topShift (assignment σ)
  let u := botShift (assignment σ)
  have ht (r : Fin s) :
      grid s a m (inl r) (σ (inl r)) =
        (((2*r.val+3 : ℕ) : PowerSeries (Q s m)) - (v r : PowerSeries (Q s m))) *
          X ^ weight s a (v r) := by
    apply if_pos
    exact ⟨h.top r,h.top_le r⟩
  have hb (i : Fin a) :
      grid s a m (inr i) (σ (inr i)) = C _ (label s m (u i)) := by
    apply if_pos
    exact ⟨h.bot i,h.bot_le i⟩
  rw [term, Fintype.prod_sum_type]
  simp only [ht, hb, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    amp, Algebra.smul_def, diag, map_mul, map_prod, map_sub, map_intCast, map_natCast]
  unfold code
  unfold v u
  ring

theorem term_coeff (σ : Perm (Fin s ⊕ Fin a)) (h : Fits (assignment σ)) (m k : ℕ) :
    coeff (Q s m) k (term m σ) =
      if k = code a (topShift (assignment σ))
      then amp σ • ∏ i, label s m (botShift (assignment σ) i) else 0 := by
  rw [grid_term σ h, coeff_C_mul, coeff_X_pow]
  split <;> simp

theorem amp_ne (σ : Perm (Fin s ⊕ Fin a)) (h : diag s (topShift (assignment σ)) ≠ 0) :
    amp σ ≠ 0 := by
  exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) h

theorem diag_zero {b : ℕ} (hs : s+1 = a+b) (hb : 0 < b) (hm : m = 2*a+b-2)
    (u : Fin a → ℕ) (hu : Monotone u) (hd : diag s (heights s u) = 0) :
    ∏ i, label s m (u i) = 0 := by
  obtain ⟨r,_,hr⟩ := Finset.prod_eq_zero_iff.mp hd
  have he : 2*r.val+3 = heights s u r := Nat.cast_injective (sub_eq_zero.mp hr)
  have := heights_bound u r
  have ht := prefix_vanish (s := s) (m := m) u hu r.val he.le (by omega)
  simp only [label, ← map_prod]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ht

end FQHEResearch.LaughlinE03