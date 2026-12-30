import FQHEResearch.LaughlinE03Transfer

/-! Direct induction for the monic square. In the step adjoining qₘ the
coefficient of qₘ is first reduced modulo the constant term. -/

noncomputable section
namespace FQHEResearch.LaughlinE03

theorem L_zero (m : ℕ) (f : P) : f ∈ L 0 m :=
  mem_extend.mpr ⟨f, by simp⟩

theorem last_one (s : ℕ) : Last (s+1) 1 := by
  intro f hf
  rw [I, I, bot_sup_eq, q_zero, q_one] at hf
  obtain ⟨p,hp⟩ := Ideal.mem_span_singleton'.mp hf
  have he : p * z (s+1) 0 = 2 * f * z s 0 := by
    apply mul_right_cancel₀ (z_ne (s+1))
    rw [mul_assoc p, hp, z_tail]
    ring
  have hh := congrArg (kill s) he
  rw [map_mul, kill_head, mul_zero, map_mul, map_mul, map_ofNat, kill_fix le_rfl] at hh
  have h0 := (mul_eq_zero.mp hh.symm).resolve_right (z_ne s)
  have hu : IsUnit (2 : P) := by simpa using cast_unit (n := 2) (by omega)
  have h1 := (mul_eq_zero.mp h0).resolve_left hu.ne_zero
  exact Submodule.mem_sup_right (by simpa [h1] using kill_sub s f)

theorem ann_two (s : ℕ) : Ann s 2 := by
  intro f hf
  rw [I, I, I, bot_sup_eq, q_zero, q_one] at hf
  obtain ⟨p,hp⟩ := mem_extend.mp hf
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp hp
  have he : f = r * z s 0 + (p * 2) * z s 1 := by
    apply mul_right_cancel₀ (z_ne s)
    rw [add_mul, mul_assoc r, hr]
    ring
  rw [he]
  exact (A s 2).add_mem (Submodule.mem_sup_left (Submodule.mem_sup_right
    (Ideal.mem_span_singleton'.mpr ⟨r,rfl⟩))) (Submodule.mem_sup_right
    (Ideal.mem_span_singleton'.mpr ⟨p*2,rfl⟩))

theorem ann_all {s : ℕ} (hl : ∀ m, Last s m) {m : ℕ} (hm : 2 ≤ m) :
    Ann (s+1) m := by
  induction m, hm using Nat.le_induction with
  | base => exact ann_two _
  | succ m hm ih =>
    intro f hf
    rw [I] at hf
    obtain ⟨g,hg⟩ := mem_extend.mp hf
    have ht : g * q (s+1) m ∈ L (s+1) m :=
      mem_extend.mpr ⟨f, by simpa using (I (s+1) m).neg_mem hg⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hm
    cases i with
    | zero => exact ann_weaken ih hg (lower_two ht)
    | succ j => exact ann_advance ih (by omega) hg (lower_last (hl (j+1)) ht)

theorem shift_product {t m : ℕ} (hl : ∀ i < t, ∀ j, Last i j) (f : P)
    (hf : f * q t (m+2) ∈ L t (m+2)) : f * z t 0 ∈ I t (m+1) := by
  cases t with
  | zero =>
    have h : (1 : P) ∈ I 0 (m+1) := by
      simpa [q_zero] using q_mem 0 (i := 0) (m := m+1) (by omega)
    simpa using Ideal.mul_mem_left _ f h
  | succ s =>
    cases m with
    | zero => exact mul_L_succ (m := 1) (lower_two hf) (by omega)
    | succ i => exact mul_A (lower_last (hl s (by omega) _) hf) (by omega)

end FQHEResearch.LaughlinE03