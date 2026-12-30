import FQHEResearch.LaughlinE03Ann

/-! Monic analog of (47)–(50). No flatness or formal change of variables
is needed. A second colon statement for the next relation closes the induction. -/

noncomputable section
namespace FQHEResearch.LaughlinE03

private theorem last_step {s i : ℕ} (hl : ∀ t < s+1, ∀ j, Last t j) :
    Last (s+1) (i+3) := by
  intro f hf
  have hh := lower_last (hl s (by omega) (i+1)) (f := f) (Submodule.mem_sup_left hf)
  obtain ⟨r,hr⟩ := mem_extend.mp hh
  have ht := (I (s+1) (i+3)).sub_mem hf (mul_L hr (by omega))
  rw [sub_mul, sub_sub_cancel] at ht
  have ha := ann_all (hl s (by omega)) (by omega : 2 ≤ i+3) _ (last_to_first r ht)
  have hm := kill_A (m := i+2) ha
  rw [map_mul, kill_q] at hm
  have hu := shift_product (t := s) (m := i) (fun t h => hl t (by omega)) _ hm
  have hw : r * z (s+1) 1 ∈ L (s+1) (i+3) := by
    apply lift_I (m := i+1)
    rw [map_mul, z_tail, kill_fix le_rfl]
    exact hu
  simpa using (L (s+1) (i+3)).add_mem hr hw

theorem last_all (s m : ℕ) : Last s m := by
  induction s using Nat.strong_induction_on generalizing m with
  | h s ih =>
    cases s with
    | zero => exact fun f _ => L_zero _ f
    | succ t =>
      match m with
      | 0 =>
        intro f hf
        rw [I, Submodule.mem_bot, q_zero] at hf
        rw [(mul_eq_zero.mp hf).resolve_right (mul_ne_zero (z_ne _) (z_ne _))]
        exact Submodule.zero_mem _
      | 1 => exact last_one t
      | 2 => exact fun _ hf => lower_two (Submodule.mem_sup_left hf)
      | i+3 => exact last_step ih

/-- The kernel of multiplication by the constant coefficient, (50). -/
theorem colon {s m : ℕ} (hm : 2 ≤ m) (f : P) :
    f * z s 0 ∈ I s m ↔ f ∈ A s m := by
  refine ⟨?_, fun h => mul_A h hm⟩
  cases s with
  | zero => exact fun _ => Submodule.mem_sup_left (L_zero _ f)
  | succ s => exact ann_all (last_all s) hm f

end FQHEResearch.LaughlinE03