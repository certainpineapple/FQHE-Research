import FQHEResearch.StaticD03Gaussian

/-! Vanishing Gaussian energy annihilates every linear test on the
pair monomials, including evaluations with polynomial spectator factors. -/

namespace FQHEResearch.StaticD03.Chart
noncomputable section

def recover (m : Mode) : Powers :=
  ⟨m.1.toNat + m.2.val, (-m.1).toNat + m.2.val⟩

theorem recover_mode {u : Powers} (hu : u.bar ≤ 2) : recover (mode u) = u := by
  obtain ⟨a,b⟩ := u
  simp only [mode, recover, Powers.mk.injEq]
  simp only at hu
  constructor <;> omega

variable {ι W : Type} [Fintype ι] [AddCommGroup W] [Module ℝ W]

theorem gaussian_annihilate (u : ι → Powers) (hu : ∀ i, (u i).bar ≤ 2)
    (x : ι → ℝ) (hz : gaussianNorm u x = 0) (f : Powers → W) :
    ∑ i, x i • f (u i) = 0 := by
  let T := Finset.univ.image (mode ∘ u)
  have hsum : ∑ k ∈ T, collect (mode ∘ u) x k • f (recover k) = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨d,k⟩ _
    rw [(gaussian_zero_iff u hu x).mp hz d k, zero_smul]
  simp only [collect, Finset.sum_smul] at hsum
  rw [Finset.sum_comm] at hsum
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hsum
  rw [Finset.sum_eq_single_of_mem (mode (u i)) (Finset.mem_image.mpr
    ⟨i, Finset.mem_univ _, rfl⟩)]
  · simp [recover_mode (hu i)]
  · intro k _ hk
    simp [Ne.symm hk]

theorem gaussian_of_annihilate (u : ι → Powers) (x : ι → ℝ)
    (hz : ∀ f : Powers → ℝ, ∑ i, x i * f (u i) = 0) : gaussianNorm u x = 0 := by
  unfold gaussianNorm
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, hz (fun w => gaussian w (u j)), zero_mul]

end
end FQHEResearch.StaticD03.Chart