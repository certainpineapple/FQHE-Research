import FQHEResearch.LaughlinE03Square

/-! Setting the constant coefficient to zero. The same endomorphism handles
the shifts in the annihilator and in the degree filtration. -/

noncomputable section
namespace FQHEResearch.LaughlinE03

def kill (s : ℕ) : P →ₐ[ℂ] P :=
  MvPolynomial.aeval fun i => if i = s then 0 else MvPolynomial.X i

variable {s t m i : ℕ} {f : P}

@[simp] theorem kill_head (s : ℕ) : kill s (z (s+1) 0) = 0 := by simp [kill]

theorem kill_fix (h : t ≤ s) (i : ℕ) : kill s (z t i) = z t i := by
  induction t generalizing i with
  | zero => cases i <;> simp [z, Z, Polynomial.coeff_one]
  | succ t ih =>
    cases i with
    | zero => simp [kill, show t ≠ s by omega]
    | succ i => simp [ih (by omega)]

theorem kill_sub (s : ℕ) (f : P) : f - kill s f ∈ Ideal.span {z (s+1) 0} := by
  let J : Ideal P := Ideal.span {z (s+1) 0}
  let p := Ideal.Quotient.mkₐ ℂ J
  have he : p = p.comp (kill s) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, kill, MvPolynomial.aeval_X]
    split
    · subst i
      rw [map_zero]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.subset_span (by simp)
    · rfl
  apply Ideal.Quotient.eq.mp
  exact DFunLike.congr_fun he f

theorem kill_q (s i : ℕ) : kill s (q (s+1) (i+2)) = q s i := by
  rw [q_tail, map_add, map_mul, map_mul, kill_head, zero_mul, mul_zero, add_zero]
  unfold q
  rw [coeff_prod, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (kill_fix le_rfl j) (kill_fix le_rfl _))

theorem kill_mem (h : f ∈ L (s+1) m) : kill s f ∈ I s (m-2) := by
  have hle : L (s+1) m ≤ Ideal.comap (kill s) (I s (m-2)) := by
    refine sup_le (I_le _ _ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · intro j hj
      rw [Ideal.mem_comap]
      match j with
      | 0 => simp [q_zero, kill]
      | 1 => simp [q_one, kill]
      | j+2 => rw [kill_q]; exact q_mem _ (by omega)
    · simp [Ideal.mem_comap, kill]
  exact hle h

theorem shift_I (s m : ℕ) : I s m ≤ L (s+1) (m+2) := by
  apply I_le
  intro i hi
  have h := q_mem (s+1) (i := i+2) (m := m+2) (by omega)
  rw [q_tail] at h
  refine ((L (s+1) (m+2)).add_mem_iff_left ?_).mp (Submodule.mem_sup_left h)
  exact Submodule.mem_sup_right (Ideal.mul_mem_left _ _
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))

theorem shift_L (s m : ℕ) : L s m ≤ A (s+1) (m+1) := by
  refine sup_le (le_sup_of_le_left (shift_I s m)) ?_
  rw [A, z_tail]; exact le_sup_right

theorem lift_I (h : kill s f ∈ I s m) : f ∈ L (s+1) (m+2) := by
  have a : f - kill s f ∈ L (s+1) (m+2) := Submodule.mem_sup_right (kill_sub _ _)
  simpa using (L (s+1) (m+2)).add_mem a (shift_I s m h)

theorem lift_L (h : kill s f ∈ L s m) : f ∈ A (s+1) (m+1) := by
  have a : f - kill s f ∈ A (s+1) (m+1) :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (kill_sub _ _))
  simpa using (A (s+1) (m+1)).add_mem a (shift_L s m h)

theorem kill_A (h : f ∈ A (s+1) (m+1)) : kill s f ∈ L s m := by
  obtain ⟨p,hp⟩ := mem_extend.mp h
  have hh := kill_mem hp
  rw [map_sub, map_mul, z_tail, kill_fix le_rfl] at hh
  exact mem_extend.mpr ⟨_, hh⟩

end FQHEResearch.LaughlinE03