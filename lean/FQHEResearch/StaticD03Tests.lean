import FQHEResearch.StaticD03Spectators

/-! The zero-energy test on a full Slater sum. The test functions
may take values in any real vector space. -/

namespace FQHEResearch.StaticD03.Chart
noncomputable section

variable {ι W : Type} [Fintype ι] {s : ℕ}

abbrev Index (ι : Type) (s : ℕ) := ι × Equiv.Perm (Fin s)

def assign (u : ι → Word s) (i : Index ι s) := u i.1 ∘ i.2

def signed (s p : ℕ) (x : ι → ℝ) (i : Index ι s) := x i.1 * exchange p i.2

theorem energy_kernel (p : ℕ) (u : ι → Word s) (x : ι → ℝ) :
    energy p u 0 x = 0 ↔ ∀ e v, row p (assign u) (signed s p x) e v = 0 := by
  rw [← labelled_kernel]
  change quad (fun a b => entry p a b 0) u x = 0 ↔ _
  simp only [entry, ← inv_mul_eq_div]
  rw [quad_scale, mul_eq_zero, or_iff_right (by positivity : (Nat.factorial s : ℝ)⁻¹ ≠ 0)]
  rw [quad_combine (fun a b => labelled p a b 0)
    (fun (a : Word s) (σ : Equiv.Perm (Fin s)) => a ∘ σ) (fun _ σ => exchange p σ)]
  rfl

variable [AddCommGroup W] [Module ℝ W]

theorem test_row {p : ℕ} (u : ι → Word s) (x : ι → ℝ) (e : StaticD01.Pair s) (v : Word s)
    (hz : row p u x e v = 0) {k h : ℕ} (hk : k+h < p) (f : Powers → W) :
    ∑ i : ι × Side, amplitude (fun i => extract (u i) e) (restrict (others e ∘ u) x v) k h i •
       f (jetMode (fun i => extract (u i) e) k h i) = 0 :=
  gaussian_annihilate _ (jetMode_bar _ k h) _ ((contact_kernel p _ _).mp hz k h hk) f

theorem test_all {p : ℕ} (u : ι → Word s) (x : ι → ℝ) (e : StaticD01.Pair s)
    (hz : ∀ v, row p u x e v = 0) {k h : ℕ} (hk : k+h < p) (f : Word s → Powers → W) :
    ∑ i : ι × Side, amplitude (fun i => extract (u i) e) x k h i •
       f (others e (u i.1)) (jetMode (fun i => extract (u i) e) k h i) = 0 := by
  let V := Finset.univ.image (others e ∘ u)
  have ht := Finset.sum_eq_zero (s := V) (fun v _ => test_row u x e v (hz v) hk (f v))
  rw [Finset.sum_comm] at ht
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
  rw [Finset.sum_eq_single_of_mem (others e (u i.1))
    (Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, rfl⟩)]
  · simp [amplitude, restrict]
  · intro v _ hv
    simp [amplitude, restrict, Ne.symm hv]

end
end FQHEResearch.StaticD03.Chart